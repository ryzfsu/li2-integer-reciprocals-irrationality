/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G010.Coordinates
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
def q11EdgeS003G010082P03U : Rat := ((138488287759384544271 : Rat) / 79006820485830051250)
def q11EdgeS003G010082P03LogArgument : Rat := ((19540283566037143666157559256674358921441 : Rat) / 6242077683280175055429888697577626562500)
def q11EdgeS003G010082P03AtanArgument : Rat := ((138488287759384544271 : Rat) / 19007307003125000000)
theorem q11EdgeS003G010082P03U_exact : q11EdgeS003G010082X - pinnedEdge 3 = q11EdgeS003G010082P03U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79006820485830051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 32 - (20 : Int) * 316027281943320205000) * (79006820485830051250 : Int) = (138488287759384544271 : Int) * 316027281943320205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G010082X - pinnedEdge 3) = N3.frac (138488287759384544271) (79006820485830051250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082P03U = N3.frac (138488287759384544271) (79006820485830051250) := rfl
  have hInt9 : (79006820485830051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79006820485830051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (138488287759384544271 : Int) * 79006820485830051250 = (138488287759384544271 : Int) * 79006820485830051250 := rfl
  have hBridge12 : (q11EdgeS003G010082X - pinnedEdge 3) = q11EdgeS003G010082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082P03LogArgument_exact : q11EdgeS003G010082P03U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082P03LogArgument := by
  have hBridge1 : q11EdgeS003G010082P03U = N3.frac (138488287759384544271) (79006820485830051250) := rfl
  have hInt2 : (79006820485830051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79006820485830051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6242077683280175055429888697577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138488287759384544271 : Int) * (138488287759384544271 : Int) * (6242077683280175055429888697577626562500 : Int) = (19179005846526098997397793631674358921441 : Int) * 79006820485830051250 * 79006820485830051250 := rfl
  have hBridge6 : (q11EdgeS003G010082P03U * q11EdgeS003G010082P03U) = N3.frac (19179005846526098997397793631674358921441) (6242077683280175055429888697577626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03U ^ 2) = (q11EdgeS003G010082P03U * q11EdgeS003G010082P03U) := pow_two q11EdgeS003G010082P03U
  have hBridge8 : (q11EdgeS003G010082P03U ^ 2) = N3.frac (19179005846526098997397793631674358921441) (6242077683280175055429888697577626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt10 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15205845602500000 : Int) * (15205845602500000 : Int) * (3994929717299312035475128766449681 : Int) = (231217740487068588006250000000000 : Int) * 63205456388664041 * 63205456388664041 := rfl
  have hBridge14 : (q11EdgeS003G010082Y * q11EdgeS003G010082Y) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G010082Y ^ 2) = (q11EdgeS003G010082Y * q11EdgeS003G010082Y) := pow_two q11EdgeS003G010082Y
  have hBridge16 : (q11EdgeS003G010082Y ^ 2) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := hBridge15.trans hBridge14
  have hInt17 : (6242077683280175055429888697577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6242077683280175055429888697577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19179005846526098997397793631674358921441 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 6242077683280175055429888697577626562500) * (6242077683280175055429888697577626562500 : Int) = (19540283566037143666157559256674358921441 : Int) * 6242077683280175055429888697577626562500 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082P03U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (19540283566037143666157559256674358921441) (6242077683280175055429888697577626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082P03LogArgument = N3.frac (19540283566037143666157559256674358921441) (6242077683280175055429888697577626562500) := rfl
  have hInt23 : (6242077683280175055429888697577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6242077683280175055429888697577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19540283566037143666157559256674358921441 : Int) * 6242077683280175055429888697577626562500 = (19540283566037143666157559256674358921441 : Int) * 6242077683280175055429888697577626562500 := rfl
  have hBridge26 : ((q11EdgeS003G010082P03U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082P03AtanArgument_exact : q11EdgeS003G010082P03U / q11EdgeS003G010082Y = q11EdgeS003G010082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G010082P03U = N3.frac (138488287759384544271) (79006820485830051250) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (79006820485830051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19007307003125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138488287759384544271 : Int) * 63205456388664041 * (19007307003125000000 : Int) = (138488287759384544271 : Int) * 79006820485830051250 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082P03U / q11EdgeS003G010082Y) = N3.frac (138488287759384544271) (19007307003125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082P03AtanArgument = N3.frac (138488287759384544271) (19007307003125000000) := rfl
  have hInt10 : (19007307003125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19007307003125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138488287759384544271 : Int) * 19007307003125000000 = (138488287759384544271 : Int) * 19007307003125000000 := rfl
  have hBridge13 : (q11EdgeS003G010082P03U / q11EdgeS003G010082Y) = q11EdgeS003G010082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082P03LogK : Int := 2
def q11EdgeS003G010082P03LogDown : Rat := ((860481480727 : Rat) / 1099511627776)
def q11EdgeS003G010082P03LogUp : Rat := ((107560185091 : Rat) / 137438953472)
def q11EdgeS003G010082P03LogY : Rat := ((-239030147049 : Rat) / 1959993108503)
theorem q11EdgeS003G010082P03LogK_exact : logRed q11EdgeS003G010082P03LogArgument = q11EdgeS003G010082P03LogK := by
  have hBridge1 : q11EdgeS003G010082P03LogArgument = N3.frac (19540283566037143666157559256674358921441) (6242077683280175055429888697577626562500) := rfl
  have hInt2 : (6242077683280175055429888697577626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-543098082645717722681782635493496171839 : Int) * 19540283566037143666157559256674358921441 + (1700121510421783841206709372315112880280 : Int) * 6242077683280175055429888697577626562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082P03LogArgument.num = (19540283566037143666157559256674358921441 : Int) ∧ q11EdgeS003G010082P03LogArgument.den = (6242077683280175055429888697577626562500 : Nat) := N3.canonical hInt2 (-543098082645717722681782635493496171839) (1700121510421783841206709372315112880280) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19540283566037143666157559256674358921441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19540283566037143666157559256674358921441 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19540283566037143666157559256674358921441 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6242077683280175055429888697577626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6242077683280175055429888697577626562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6242077683280175055429888697577626562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6242077683280175055429888697577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12484155366560350110859777395155253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19540283566037143666157559256674358921441 : Int) * 1 * (12484155366560350110859777395155253125000 : Int) = (19540283566037143666157559256674358921441 : Int) * 6242077683280175055429888697577626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082P03LogArgument / pow2z (1 : Int)) = N3.frac (19540283566037143666157559256674358921441) (12484155366560350110859777395155253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12484155366560350110859777395155253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12484155366560350110859777395155253124999 rfl
  have hInt41 : (4 : Int) * 12484155366560350110859777395155253125000 < (19540283566037143666157559256674358921441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8684229231870030555033568189402064264322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G010082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G010082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19540283566037143666157559256674358921441 : Int) - (Nat.log2 6242077683280175055429888697577626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G010082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G010082P03LogDown_exact : rdn (q11EdgeS003G010082P03LogArgument / pow2z q11EdgeS003G010082P03LogK) = q11EdgeS003G010082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G010082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P03LogArgument = N3.frac (19540283566037143666157559256674358921441) (6242077683280175055429888697577626562500) := rfl
  have hInt10 : (6242077683280175055429888697577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19540283566037143666157559256674358921441 : Int) * 1 * (24968310733120700221719554790310506250000 : Int) = (19540283566037143666157559256674358921441 : Int) * 6242077683280175055429888697577626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P03LogArgument / pow2z q11EdgeS003G010082P03LogK) = N3.frac (19540283566037143666157559256674358921441) (24968310733120700221719554790310506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24968310733120700221719554790310506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (860481480727 : Int) * 24968310733120700221719554790310506250000 ≤ (19540283566037143666157559256674358921441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10574773654146589495610559969873573795216 rfl
  have hInt18 : (19540283566037143666157559256674358921441 : Int) * 1099511627776 < ((860481480727 : Int)+1) * 24968310733120700221719554790310506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14393537078974110726108994820436932454783 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082P03LogArgument / pow2z q11EdgeS003G010082P03LogK)) = N3.frac (860481480727) 1099511627776 := root129_rdn_cert (860481480727 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P03LogDown = N3.frac (860481480727) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (860481480727 : Int) * 1099511627776 = (860481480727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082P03LogArgument / pow2z q11EdgeS003G010082P03LogK)) = q11EdgeS003G010082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P03LogUp_exact : rup (q11EdgeS003G010082P03LogArgument / pow2z q11EdgeS003G010082P03LogK) = q11EdgeS003G010082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G010082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P03LogArgument = N3.frac (19540283566037143666157559256674358921441) (6242077683280175055429888697577626562500) := rfl
  have hInt10 : (6242077683280175055429888697577626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19540283566037143666157559256674358921441 : Int) * 1 * (24968310733120700221719554790310506250000 : Int) = (19540283566037143666157559256674358921441 : Int) * 6242077683280175055429888697577626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P03LogArgument / pow2z q11EdgeS003G010082P03LogK) = N3.frac (19540283566037143666157559256674358921441) (24968310733120700221719554790310506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24968310733120700221719554790310506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((860481480728 : Int)-1) * 24968310733120700221719554790310506250000 < (19540283566037143666157559256674358921441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10574773654146589495610559969873573795215 rfl
  have hInt18 : (19540283566037143666157559256674358921441 : Int) * 1099511627776 ≤ (860481480728 : Int) * 24968310733120700221719554790310506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14393537078974110726108994820436932454784 rfl
  have hBridge19 : (rup (q11EdgeS003G010082P03LogArgument / pow2z q11EdgeS003G010082P03LogK)) = N3.frac (860481480728) 1099511627776 := root129_rup_cert (860481480728 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P03LogUp = N3.frac (107560185091) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (860481480728 : Int) * 137438953472 = (107560185091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082P03LogArgument / pow2z q11EdgeS003G010082P03LogK)) = q11EdgeS003G010082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P03LogY_exact : logCoordinate q11EdgeS003G010082P03LogDown = q11EdgeS003G010082P03LogY := by
  have hBridge1 : q11EdgeS003G010082P03LogDown = N3.frac (860481480727) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((860481480727 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-239030147049 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082P03LogDown - (1 : Rat)) = N3.frac (-239030147049) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((860481480727 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1959993108503 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082P03LogDown + (1 : Rat)) = N3.frac (1959993108503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-239030147049 : Int) * 1099511627776 * (1959993108503 : Int) = (-239030147049 : Int) * 1099511627776 * (1959993108503 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082P03LogDown - (1 : Rat)) / (q11EdgeS003G010082P03LogDown + (1 : Rat))) = N3.frac (-239030147049) (1959993108503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082P03LogDown = ((q11EdgeS003G010082P03LogDown - (1 : Rat)) / (q11EdgeS003G010082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082P03LogDown = N3.frac (-239030147049) (1959993108503) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt23 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-239030147049 : Int) * 1959993108503 = (-239030147049 : Int) * 1959993108503 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082P03LogDown = q11EdgeS003G010082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082P03LogH0 : Rat := ((323722773865332709062801306700097646011697510748895602547535643560047135790987286872471493335315908648821149812066056248792268 : Rat) / 322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865)
def q11EdgeS003G010082P03LogH1 : Rat := ((84605133342599674568525159832018164384957281476576293347325164302724059482994216693091494467069584609 : Rat) / 251546534763437485929009094419690041923857011879190332740115260355502287547827671848104845255287557955)
def q11EdgeS003G010082P03LogH2 : Rat := ((4412257393402004200936815482818079897405537232109039097055922980820474599008 : Rat) / 21826695793693997631207055340275090447061325123203214090272729954495838335665)
def q11EdgeS003G010082P03LogH3 : Rat := ((164235221832544127769133722733884010736709560836375 : Rat) / 1136341591153666152345660908890829442305213705792237)
def q11EdgeS003G010082P03LogH4 : Rat := ((42771521539956179110586708 : Rat) / 380315725552546020359199891)
def q11EdgeS003G010082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P03LogP1 : Rat := ((57135411198266563408401 : Rat) / 3841572985379252730901009)
def q11EdgeS003G010082P03LogP2 : Rat := ((3264455212795004215102734141399494358317376801 : Rat) / 14757683001995664316177414401179603146820957218081)
def q11EdgeS003G010082P03LogP3 : Rat := ((186515990921367341018133005052216531924850074410171867941379965905201 : Rat) / 56692716347257136704433909974740494667691753566761595039669428453235943729)
def q11EdgeS003G010082P03LogP4 : Rat := ((10656667836344476251740210868714963040232074827655834653708191994375538528819905549812993601 : Rat) / 217789207587391762709098783047350685648361049246052236138627931043724924283833482119571294593322561)
def q11EdgeS003G010082P03LogP5 : Rat := ((608873098832883297519776004709271278675782938313774098519619499042045042268493322647909792588130791460439762642001 : Rat) / 836653136374878373973089374377124543845118868524112030126567667762332103433558617574488318354490633523839218600076497364049)
def q11EdgeS003G010082P03LogP6 : Rat := ((34788214869379584376247147872802934591589464684278904076054385503573351522881924390278065867793681665068089899409518568211397215318850401 : Rat) / 3214064086830556580902814190096960730237492486357420232235355748111615098829490576844791114501408760731937921413170186162980988962054711917254425441)
theorem q11EdgeS003G010082P03LogH6_exact : hsum (q11EdgeS003G010082P03LogY ^ 2) 6 0 = q11EdgeS003G010082P03LogH6 := by
  have hBridge1 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt2 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge6 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge8 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082P03LogH5_exact : hsum (q11EdgeS003G010082P03LogY ^ 2) 5 1 = q11EdgeS003G010082P03LogH5 := by
  have hBridge1 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt2 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge6 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge8 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57135411198266563408401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3841572985379252730901009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH6)) = q11EdgeS003G010082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P03LogY ^ 2) 5 0 q11EdgeS003G010082P03LogH6 q11EdgeS003G010082P03LogH5 q11EdgeS003G010082P03LogH6_exact hBridge32
theorem q11EdgeS003G010082P03LogH4_exact : hsum (q11EdgeS003G010082P03LogY ^ 2) 4 2 = q11EdgeS003G010082P03LogH4 := by
  have hBridge1 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt2 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge6 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge8 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P03LogH4 = N3.frac (42771521539956179110586708) (380315725552546020359199891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42257302839171780039911099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57135411198266563408401 : Int) * (1 : Int) * (42257302839171780039911099 : Int) = (57135411198266563408401 : Int) * 3841572985379252730901009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH5) = N3.frac (57135411198266563408401) (42257302839171780039911099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42257302839171780039911099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (380315725552546020359199891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42257302839171780039911099 + (57135411198266563408401 : Int) * 9) * (380315725552546020359199891 : Int) = (42771521539956179110586708 : Int) * 9 * 42257302839171780039911099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH5)) = N3.frac (42771521539956179110586708) (380315725552546020359199891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (380315725552546020359199891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380315725552546020359199891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42771521539956179110586708 : Int) * 380315725552546020359199891 = (42771521539956179110586708 : Int) * 380315725552546020359199891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH5)) = q11EdgeS003G010082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P03LogY ^ 2) 4 1 q11EdgeS003G010082P03LogH5 q11EdgeS003G010082P03LogH4 q11EdgeS003G010082P03LogH5_exact hBridge32
theorem q11EdgeS003G010082P03LogH3_exact : hsum (q11EdgeS003G010082P03LogY ^ 2) 3 3 = q11EdgeS003G010082P03LogH3 := by
  have hBridge1 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt2 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge6 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge8 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P03LogH3 = N3.frac (164235221832544127769133722733884010736709560836375) (1136341591153666152345660908890829442305213705792237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P03LogH4 = N3.frac (42771521539956179110586708) (380315725552546020359199891) := rfl
  have hInt19 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (380315725552546020359199891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162334513021952307477951558412975634615030529398891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57135411198266563408401 : Int) * (42771521539956179110586708 : Int) * (162334513021952307477951558412975634615030529398891 : Int) = (271529830084545755883166331558339445954147348212 : Int) * 3841572985379252730901009 * 380315725552546020359199891 := rfl
  have hBridge23 : ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH4) = N3.frac (271529830084545755883166331558339445954147348212) (162334513021952307477951558412975634615030529398891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162334513021952307477951558412975634615030529398891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1136341591153666152345660908890829442305213705792237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 162334513021952307477951558412975634615030529398891 + (271529830084545755883166331558339445954147348212 : Int) * 7) * (1136341591153666152345660908890829442305213705792237 : Int) = (164235221832544127769133722733884010736709560836375 : Int) * 7 * 162334513021952307477951558412975634615030529398891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH4)) = N3.frac (164235221832544127769133722733884010736709560836375) (1136341591153666152345660908890829442305213705792237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1136341591153666152345660908890829442305213705792237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1136341591153666152345660908890829442305213705792237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164235221832544127769133722733884010736709560836375 : Int) * 1136341591153666152345660908890829442305213705792237 = (164235221832544127769133722733884010736709560836375 : Int) * 1136341591153666152345660908890829442305213705792237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH4)) = q11EdgeS003G010082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P03LogY ^ 2) 3 2 q11EdgeS003G010082P03LogH4 q11EdgeS003G010082P03LogH3 q11EdgeS003G010082P03LogH4_exact hBridge32
theorem q11EdgeS003G010082P03LogH2_exact : hsum (q11EdgeS003G010082P03LogY ^ 2) 2 4 = q11EdgeS003G010082P03LogH2 := by
  have hBridge1 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt2 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge6 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge8 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P03LogH2 = N3.frac (4412257393402004200936815482818079897405537232109039097055922980820474599008) (21826695793693997631207055340275090447061325123203214090272729954495838335665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P03LogH3 = N3.frac (164235221832544127769133722733884010736709560836375) (1136341591153666152345660908890829442305213705792237) := rfl
  have hInt19 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1136341591153666152345660908890829442305213705792237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4365339158738799526241411068055018089412265024640642818054545990899167667133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57135411198266563408401 : Int) * (164235221832544127769133722733884010736709560836375 : Int) * (4365339158738799526241411068055018089412265024640642818054545990899167667133 : Int) = (9383646932640934939080882952612361598654441493679255800275397984261386375 : Int) * 3841572985379252730901009 * 1136341591153666152345660908890829442305213705792237 := rfl
  have hBridge23 : ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH3) = N3.frac (9383646932640934939080882952612361598654441493679255800275397984261386375) (4365339158738799526241411068055018089412265024640642818054545990899167667133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4365339158738799526241411068055018089412265024640642818054545990899167667133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21826695793693997631207055340275090447061325123203214090272729954495838335665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4365339158738799526241411068055018089412265024640642818054545990899167667133 + (9383646932640934939080882952612361598654441493679255800275397984261386375 : Int) * 5) * (21826695793693997631207055340275090447061325123203214090272729954495838335665 : Int) = (4412257393402004200936815482818079897405537232109039097055922980820474599008 : Int) * 5 * 4365339158738799526241411068055018089412265024640642818054545990899167667133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH3)) = N3.frac (4412257393402004200936815482818079897405537232109039097055922980820474599008) (21826695793693997631207055340275090447061325123203214090272729954495838335665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21826695793693997631207055340275090447061325123203214090272729954495838335665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21826695793693997631207055340275090447061325123203214090272729954495838335665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4412257393402004200936815482818079897405537232109039097055922980820474599008 : Int) * 21826695793693997631207055340275090447061325123203214090272729954495838335665 = (4412257393402004200936815482818079897405537232109039097055922980820474599008 : Int) * 21826695793693997631207055340275090447061325123203214090272729954495838335665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH3)) = q11EdgeS003G010082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P03LogY ^ 2) 2 3 q11EdgeS003G010082P03LogH3 q11EdgeS003G010082P03LogH2 q11EdgeS003G010082P03LogH3_exact hBridge32
theorem q11EdgeS003G010082P03LogH1_exact : hsum (q11EdgeS003G010082P03LogY ^ 2) 1 5 = q11EdgeS003G010082P03LogH1 := by
  have hBridge1 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt2 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge6 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge8 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P03LogH1 = N3.frac (84605133342599674568525159832018164384957281476576293347325164302724059482994216693091494467069584609) (251546534763437485929009094419690041923857011879190332740115260355502287547827671848104845255287557955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P03LogH2 = N3.frac (4412257393402004200936815482818079897405537232109039097055922980820474599008) (21826695793693997631207055340275090447061325123203214090272729954495838335665) := rfl
  have hInt19 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21826695793693997631207055340275090447061325123203214090272729954495838335665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83848844921145828643003031473230013974619003959730110913371753451834095849275890616034948418429185985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57135411198266563408401 : Int) * (4412257393402004200936815482818079897405537232109039097055922980820474599008 : Int) * (83848844921145828643003031473230013974619003959730110913371753451834095849275890616034948418429185985 : Int) = (252096140484615308507376119596050136779425838948727477984470283629987877906108692352182016213466208 : Int) * 3841572985379252730901009 * 21826695793693997631207055340275090447061325123203214090272729954495838335665 := rfl
  have hBridge23 : ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH2) = N3.frac (252096140484615308507376119596050136779425838948727477984470283629987877906108692352182016213466208) (83848844921145828643003031473230013974619003959730110913371753451834095849275890616034948418429185985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83848844921145828643003031473230013974619003959730110913371753451834095849275890616034948418429185985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (251546534763437485929009094419690041923857011879190332740115260355502287547827671848104845255287557955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83848844921145828643003031473230013974619003959730110913371753451834095849275890616034948418429185985 + (252096140484615308507376119596050136779425838948727477984470283629987877906108692352182016213466208 : Int) * 3) * (251546534763437485929009094419690041923857011879190332740115260355502287547827671848104845255287557955 : Int) = (84605133342599674568525159832018164384957281476576293347325164302724059482994216693091494467069584609 : Int) * 3 * 83848844921145828643003031473230013974619003959730110913371753451834095849275890616034948418429185985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH2)) = N3.frac (84605133342599674568525159832018164384957281476576293347325164302724059482994216693091494467069584609) (251546534763437485929009094419690041923857011879190332740115260355502287547827671848104845255287557955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (251546534763437485929009094419690041923857011879190332740115260355502287547827671848104845255287557955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (251546534763437485929009094419690041923857011879190332740115260355502287547827671848104845255287557955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84605133342599674568525159832018164384957281476576293347325164302724059482994216693091494467069584609 : Int) * 251546534763437485929009094419690041923857011879190332740115260355502287547827671848104845255287557955 = (84605133342599674568525159832018164384957281476576293347325164302724059482994216693091494467069584609 : Int) * 251546534763437485929009094419690041923857011879190332740115260355502287547827671848104845255287557955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH2)) = q11EdgeS003G010082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P03LogY ^ 2) 1 4 q11EdgeS003G010082P03LogH2 q11EdgeS003G010082P03LogH1 q11EdgeS003G010082P03LogH2_exact hBridge32
theorem q11EdgeS003G010082P03LogH0_exact : hsum (q11EdgeS003G010082P03LogY ^ 2) 0 6 = q11EdgeS003G010082P03LogH0 := by
  have hBridge1 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt2 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge6 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge8 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P03LogH0 = N3.frac (323722773865332709062801306700097646011697510748895602547535643560047135790987286872471493335315908648821149812066056248792268) (322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P03LogH1 = N3.frac (84605133342599674568525159832018164384957281476576293347325164302724059482994216693091494467069584609) (251546534763437485929009094419690041923857011879190332740115260355502287547827671848104845255287557955) := rfl
  have hInt19 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (251546534763437485929009094419690041923857011879190332740115260355502287547827671848104845255287557955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57135411198266563408401 : Int) * (84605133342599674568525159832018164384957281476576293347325164302724059482994216693091494467069584609 : Int) * (322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 : Int) = (1611316361004535083161897564904696631326746367112470948807091471549275969067219106293490768837014742143050651036604763633403 : Int) * 3841572985379252730901009 * 251546534763437485929009094419690041923857011879190332740115260355502287547827671848104845255287557955 := rfl
  have hBridge23 : ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH1) = N3.frac (1611316361004535083161897564904696631326746367112470948807091471549275969067219106293490768837014742143050651036604763633403) (322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 + (1611316361004535083161897564904696631326746367112470948807091471549275969067219106293490768837014742143050651036604763633403 : Int) * 1) * (322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 : Int) = (323722773865332709062801306700097646011697510748895602547535643560047135790987286872471493335315908648821149812066056248792268 : Int) * 1 * 322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH1)) = N3.frac (323722773865332709062801306700097646011697510748895602547535643560047135790987286872471493335315908648821149812066056248792268) (322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323722773865332709062801306700097646011697510748895602547535643560047135790987286872471493335315908648821149812066056248792268 : Int) * 322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 = (323722773865332709062801306700097646011697510748895602547535643560047135790987286872471493335315908648821149812066056248792268 : Int) * 322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P03LogY ^ 2) * q11EdgeS003G010082P03LogH1)) = q11EdgeS003G010082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P03LogY ^ 2) 0 5 q11EdgeS003G010082P03LogH1 q11EdgeS003G010082P03LogH0 q11EdgeS003G010082P03LogH1_exact hBridge32
theorem q11EdgeS003G010082P03LogP0_exact : (q11EdgeS003G010082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P03LogP0 := by
  have hBridge1 : q11EdgeS003G010082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082P03LogP1_exact : (q11EdgeS003G010082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P03LogP1 := by
  have hBridge1 : q11EdgeS003G010082P03LogP1 = N3.frac (57135411198266563408401) (3841572985379252730901009) := rfl
  have hBridge2 : q11EdgeS003G010082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt4 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge8 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge10 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (57135411198266563408401 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1 * 3841572985379252730901009 := rfl
  have hBridge15 : (q11EdgeS003G010082P03LogP0 * (q11EdgeS003G010082P03LogY ^ 2)) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57135411198266563408401 : Int) * 3841572985379252730901009 = (57135411198266563408401 : Int) * 3841572985379252730901009 := rfl
  have hBridge19 : (q11EdgeS003G010082P03LogP0 * (q11EdgeS003G010082P03LogY ^ 2)) = q11EdgeS003G010082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P03LogY ^ 2) 0 q11EdgeS003G010082P03LogP0 q11EdgeS003G010082P03LogP1 q11EdgeS003G010082P03LogP0_exact hBridge19
theorem q11EdgeS003G010082P03LogP2_exact : (q11EdgeS003G010082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P03LogP2 := by
  have hBridge1 : q11EdgeS003G010082P03LogP2 = N3.frac (3264455212795004215102734141399494358317376801) (14757683001995664316177414401179603146820957218081) := rfl
  have hBridge2 : q11EdgeS003G010082P03LogP1 = N3.frac (57135411198266563408401) (3841572985379252730901009) := rfl
  have hBridge3 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt4 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge8 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge10 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge9.trans hBridge8
  have hInt11 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14757683001995664316177414401179603146820957218081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57135411198266563408401 : Int) * (57135411198266563408401 : Int) * (14757683001995664316177414401179603146820957218081 : Int) = (3264455212795004215102734141399494358317376801 : Int) * 3841572985379252730901009 * 3841572985379252730901009 := rfl
  have hBridge15 : (q11EdgeS003G010082P03LogP1 * (q11EdgeS003G010082P03LogY ^ 2)) = N3.frac (3264455212795004215102734141399494358317376801) (14757683001995664316177414401179603146820957218081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14757683001995664316177414401179603146820957218081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14757683001995664316177414401179603146820957218081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3264455212795004215102734141399494358317376801 : Int) * 14757683001995664316177414401179603146820957218081 = (3264455212795004215102734141399494358317376801 : Int) * 14757683001995664316177414401179603146820957218081 := rfl
  have hBridge19 : (q11EdgeS003G010082P03LogP1 * (q11EdgeS003G010082P03LogY ^ 2)) = q11EdgeS003G010082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P03LogY ^ 2) 1 q11EdgeS003G010082P03LogP1 q11EdgeS003G010082P03LogP2 q11EdgeS003G010082P03LogP1_exact hBridge19
theorem q11EdgeS003G010082P03LogP3_exact : (q11EdgeS003G010082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P03LogP3 := by
  have hBridge1 : q11EdgeS003G010082P03LogP3 = N3.frac (186515990921367341018133005052216531924850074410171867941379965905201) (56692716347257136704433909974740494667691753566761595039669428453235943729) := rfl
  have hBridge2 : q11EdgeS003G010082P03LogP2 = N3.frac (3264455212795004215102734141399494358317376801) (14757683001995664316177414401179603146820957218081) := rfl
  have hBridge3 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt4 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge8 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge10 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge9.trans hBridge8
  have hInt11 : (14757683001995664316177414401179603146820957218081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56692716347257136704433909974740494667691753566761595039669428453235943729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3264455212795004215102734141399494358317376801 : Int) * (57135411198266563408401 : Int) * (56692716347257136704433909974740494667691753566761595039669428453235943729 : Int) = (186515990921367341018133005052216531924850074410171867941379965905201 : Int) * 14757683001995664316177414401179603146820957218081 * 3841572985379252730901009 := rfl
  have hBridge15 : (q11EdgeS003G010082P03LogP2 * (q11EdgeS003G010082P03LogY ^ 2)) = N3.frac (186515990921367341018133005052216531924850074410171867941379965905201) (56692716347257136704433909974740494667691753566761595039669428453235943729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56692716347257136704433909974740494667691753566761595039669428453235943729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56692716347257136704433909974740494667691753566761595039669428453235943729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186515990921367341018133005052216531924850074410171867941379965905201 : Int) * 56692716347257136704433909974740494667691753566761595039669428453235943729 = (186515990921367341018133005052216531924850074410171867941379965905201 : Int) * 56692716347257136704433909974740494667691753566761595039669428453235943729 := rfl
  have hBridge19 : (q11EdgeS003G010082P03LogP2 * (q11EdgeS003G010082P03LogY ^ 2)) = q11EdgeS003G010082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P03LogY ^ 2) 2 q11EdgeS003G010082P03LogP2 q11EdgeS003G010082P03LogP3 q11EdgeS003G010082P03LogP2_exact hBridge19
theorem q11EdgeS003G010082P03LogP4_exact : (q11EdgeS003G010082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P03LogP4 := by
  have hBridge1 : q11EdgeS003G010082P03LogP4 = N3.frac (10656667836344476251740210868714963040232074827655834653708191994375538528819905549812993601) (217789207587391762709098783047350685648361049246052236138627931043724924283833482119571294593322561) := rfl
  have hBridge2 : q11EdgeS003G010082P03LogP3 = N3.frac (186515990921367341018133005052216531924850074410171867941379965905201) (56692716347257136704433909974740494667691753566761595039669428453235943729) := rfl
  have hBridge3 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt4 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge8 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge10 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge9.trans hBridge8
  have hInt11 : (56692716347257136704433909974740494667691753566761595039669428453235943729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217789207587391762709098783047350685648361049246052236138627931043724924283833482119571294593322561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186515990921367341018133005052216531924850074410171867941379965905201 : Int) * (57135411198266563408401 : Int) * (217789207587391762709098783047350685648361049246052236138627931043724924283833482119571294593322561 : Int) = (10656667836344476251740210868714963040232074827655834653708191994375538528819905549812993601 : Int) * 56692716347257136704433909974740494667691753566761595039669428453235943729 * 3841572985379252730901009 := rfl
  have hBridge15 : (q11EdgeS003G010082P03LogP3 * (q11EdgeS003G010082P03LogY ^ 2)) = N3.frac (10656667836344476251740210868714963040232074827655834653708191994375538528819905549812993601) (217789207587391762709098783047350685648361049246052236138627931043724924283833482119571294593322561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (217789207587391762709098783047350685648361049246052236138627931043724924283833482119571294593322561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (217789207587391762709098783047350685648361049246052236138627931043724924283833482119571294593322561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10656667836344476251740210868714963040232074827655834653708191994375538528819905549812993601 : Int) * 217789207587391762709098783047350685648361049246052236138627931043724924283833482119571294593322561 = (10656667836344476251740210868714963040232074827655834653708191994375538528819905549812993601 : Int) * 217789207587391762709098783047350685648361049246052236138627931043724924283833482119571294593322561 := rfl
  have hBridge19 : (q11EdgeS003G010082P03LogP3 * (q11EdgeS003G010082P03LogY ^ 2)) = q11EdgeS003G010082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P03LogY ^ 2) 3 q11EdgeS003G010082P03LogP3 q11EdgeS003G010082P03LogP4 q11EdgeS003G010082P03LogP3_exact hBridge19
theorem q11EdgeS003G010082P03LogP5_exact : (q11EdgeS003G010082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P03LogP5 := by
  have hBridge1 : q11EdgeS003G010082P03LogP5 = N3.frac (608873098832883297519776004709271278675782938313774098519619499042045042268493322647909792588130791460439762642001) (836653136374878373973089374377124543845118868524112030126567667762332103433558617574488318354490633523839218600076497364049) := rfl
  have hBridge2 : q11EdgeS003G010082P03LogP4 = N3.frac (10656667836344476251740210868714963040232074827655834653708191994375538528819905549812993601) (217789207587391762709098783047350685648361049246052236138627931043724924283833482119571294593322561) := rfl
  have hBridge3 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt4 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge8 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge10 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge9.trans hBridge8
  have hInt11 : (217789207587391762709098783047350685648361049246052236138627931043724924283833482119571294593322561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (836653136374878373973089374377124543845118868524112030126567667762332103433558617574488318354490633523839218600076497364049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10656667836344476251740210868714963040232074827655834653708191994375538528819905549812993601 : Int) * (57135411198266563408401 : Int) * (836653136374878373973089374377124543845118868524112030126567667762332103433558617574488318354490633523839218600076497364049 : Int) = (608873098832883297519776004709271278675782938313774098519619499042045042268493322647909792588130791460439762642001 : Int) * 217789207587391762709098783047350685648361049246052236138627931043724924283833482119571294593322561 * 3841572985379252730901009 := rfl
  have hBridge15 : (q11EdgeS003G010082P03LogP4 * (q11EdgeS003G010082P03LogY ^ 2)) = N3.frac (608873098832883297519776004709271278675782938313774098519619499042045042268493322647909792588130791460439762642001) (836653136374878373973089374377124543845118868524112030126567667762332103433558617574488318354490633523839218600076497364049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (836653136374878373973089374377124543845118868524112030126567667762332103433558617574488318354490633523839218600076497364049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (836653136374878373973089374377124543845118868524112030126567667762332103433558617574488318354490633523839218600076497364049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (608873098832883297519776004709271278675782938313774098519619499042045042268493322647909792588130791460439762642001 : Int) * 836653136374878373973089374377124543845118868524112030126567667762332103433558617574488318354490633523839218600076497364049 = (608873098832883297519776004709271278675782938313774098519619499042045042268493322647909792588130791460439762642001 : Int) * 836653136374878373973089374377124543845118868524112030126567667762332103433558617574488318354490633523839218600076497364049 := rfl
  have hBridge19 : (q11EdgeS003G010082P03LogP4 * (q11EdgeS003G010082P03LogY ^ 2)) = q11EdgeS003G010082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P03LogY ^ 2) 4 q11EdgeS003G010082P03LogP4 q11EdgeS003G010082P03LogP5 q11EdgeS003G010082P03LogP4_exact hBridge19
theorem q11EdgeS003G010082P03LogP6_exact : (q11EdgeS003G010082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P03LogP6 := by
  have hBridge1 : q11EdgeS003G010082P03LogP6 = N3.frac (34788214869379584376247147872802934591589464684278904076054385503573351522881924390278065867793681665068089899409518568211397215318850401) (3214064086830556580902814190096960730237492486357420232235355748111615098829490576844791114501408760731937921413170186162980988962054711917254425441) := rfl
  have hBridge2 : q11EdgeS003G010082P03LogP5 = N3.frac (608873098832883297519776004709271278675782938313774098519619499042045042268493322647909792588130791460439762642001) (836653136374878373973089374377124543845118868524112030126567667762332103433558617574488318354490633523839218600076497364049) := rfl
  have hBridge3 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hInt4 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge8 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge10 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge9.trans hBridge8
  have hInt11 : (836653136374878373973089374377124543845118868524112030126567667762332103433558617574488318354490633523839218600076497364049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3214064086830556580902814190096960730237492486357420232235355748111615098829490576844791114501408760731937921413170186162980988962054711917254425441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (608873098832883297519776004709271278675782938313774098519619499042045042268493322647909792588130791460439762642001 : Int) * (57135411198266563408401 : Int) * (3214064086830556580902814190096960730237492486357420232235355748111615098829490576844791114501408760731937921413170186162980988962054711917254425441 : Int) = (34788214869379584376247147872802934591589464684278904076054385503573351522881924390278065867793681665068089899409518568211397215318850401 : Int) * 836653136374878373973089374377124543845118868524112030126567667762332103433558617574488318354490633523839218600076497364049 * 3841572985379252730901009 := rfl
  have hBridge15 : (q11EdgeS003G010082P03LogP5 * (q11EdgeS003G010082P03LogY ^ 2)) = N3.frac (34788214869379584376247147872802934591589464684278904076054385503573351522881924390278065867793681665068089899409518568211397215318850401) (3214064086830556580902814190096960730237492486357420232235355748111615098829490576844791114501408760731937921413170186162980988962054711917254425441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3214064086830556580902814190096960730237492486357420232235355748111615098829490576844791114501408760731937921413170186162980988962054711917254425441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3214064086830556580902814190096960730237492486357420232235355748111615098829490576844791114501408760731937921413170186162980988962054711917254425441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34788214869379584376247147872802934591589464684278904076054385503573351522881924390278065867793681665068089899409518568211397215318850401 : Int) * 3214064086830556580902814190096960730237492486357420232235355748111615098829490576844791114501408760731937921413170186162980988962054711917254425441 = (34788214869379584376247147872802934591589464684278904076054385503573351522881924390278065867793681665068089899409518568211397215318850401 : Int) * 3214064086830556580902814190096960730237492486357420232235355748111615098829490576844791114501408760731937921413170186162980988962054711917254425441 := rfl
  have hBridge19 : (q11EdgeS003G010082P03LogP5 * (q11EdgeS003G010082P03LogY ^ 2)) = q11EdgeS003G010082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P03LogY ^ 2) 5 q11EdgeS003G010082P03LogP5 q11EdgeS003G010082P03LogP6 q11EdgeS003G010082P03LogP5_exact hBridge19
def q11EdgeS003G010082P03LogPositive : QI := ⟨((1254724263193 : Rat) / 1099511627776), ((1254724263201 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G010082P03LogPositive_exact : logPos q11EdgeS003G010082P03LogArgument q11EdgeS003G010082P03LogK = q11EdgeS003G010082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082P03LogArgument q11EdgeS003G010082P03LogK q11EdgeS003G010082P03LogDown q11EdgeS003G010082P03LogUp q11EdgeS003G010082P03LogY q11EdgeS003G010082P03LogH0 q11EdgeS003G010082P03LogP6 q11EdgeS003G010082P03LogPositive
    q11EdgeS003G010082P03LogDown_exact q11EdgeS003G010082P03LogUp_exact q11EdgeS003G010082P03LogY_exact q11EdgeS003G010082P03LogH0_exact q11EdgeS003G010082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P03LogDown = N3.frac (860481480727) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082P03LogUp = N3.frac (107560185091) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G010082P03LogY = N3.frac (-239030147049) (1959993108503) := rfl
  have hBridge7 : q11EdgeS003G010082P03LogH0 = N3.frac (323722773865332709062801306700097646011697510748895602547535643560047135790987286872471493335315908648821149812066056248792268) (322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865) := rfl
  have hBridge8 : q11EdgeS003G010082P03LogP6 = N3.frac (34788214869379584376247147872802934591589464684278904076054385503573351522881924390278065867793681665068089899409518568211397215318850401) (3214064086830556580902814190096960730237492486357420232235355748111615098829490576844791114501408760731937921413170186162980988962054711917254425441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (860481480727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 860481480726 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1959993108503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1959993108502 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-239030147049 : Int) * 1 < (0 : Int) * 1959993108503 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239030147048 rfl
  have hBridge16 : q11EdgeS003G010082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G010082P03LogY) = N3.frac (239030147049) (1959993108503) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-239030147049) (1959993108503))
  have hInt18 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-239030147049 : Int) * (323722773865332709062801306700097646011697510748895602547535643560047135790987286872471493335315908648821149812066056248792268 : Int) * (631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095 : Int) = (-77379502240140651570590931316393689268834804368415773991286903892726916729490962110016408362001185109196770340079408139650321148694217132 : Int) * 1959993108503 * 322111457504328173979639409135192949380370764381783131598728552088497859821920067766178002566478893906678099161029451485158865 := rfl
  have hBridge22 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogH0) = N3.frac (-77379502240140651570590931316393689268834804368415773991286903892726916729490962110016408362001185109196770340079408139650321148694217132) (631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77379502240140651570590931316393689268834804368415773991286903892726916729490962110016408362001185109196770340079408139650321148694217132 : Int) * (631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095 : Int) = (-154759004480281303141181862632787378537669608736831547982573807785453833458981924220032816724002370218393540680158816279300642297388434264 : Int) * 1 * 631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogH0)) = N3.frac (-154759004480281303141181862632787378537669608736831547982573807785453833458981924220032816724002370218393540680158816279300642297388434264) (631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3214064086830556580902814190096960730237492486357420232235355748111615098829490576844791114501408760731937921413170186162980988962054711917254425441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6299543460474878698049330190588760420630903723771786400478839077041333549754682792477968730275329957919627968101823959781344306740630746324657660241238836624823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239030147049 : Int) * (34788214869379584376247147872802934591589464684278904076054385503573351522881924390278065867793681665068089899409518568211397215318850401 : Int) * (6299543460474878698049330190588760420630903723771786400478839077041333549754682792477968730275329957919627968101823959781344306740630746324657660241238836624823 : Int) = (8315432115800010380852858698802933003226358502122378799827845246640472129472234475272265750378031521594320695253408841629866213295413926772662616649 : Int) * 1959993108503 * 3214064086830556580902814190096960730237492486357420232235355748111615098829490576844791114501408760731937921413170186162980988962054711917254425441 := rfl
  have hBridge32 : ((-q11EdgeS003G010082P03LogY) * q11EdgeS003G010082P03LogP6) = N3.frac (8315432115800010380852858698802933003226358502122378799827845246640472129472234475272265750378031521594320695253408841629866213295413926772662616649) (6299543460474878698049330190588760420630903723771786400478839077041333549754682792477968730275329957919627968101823959781344306740630746324657660241238836624823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1959993108503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-239030147049 : Int) * (-239030147049 : Int) * (3841572985379252730901009 : Int) = (57135411198266563408401 : Int) * 1959993108503 * 1959993108503 := rfl
  have hBridge37 : (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) = N3.frac (57135411198266563408401) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G010082P03LogY ^ 2) = (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogY) := pow_two q11EdgeS003G010082P03LogY
  have hBridge39 : (q11EdgeS003G010082P03LogY ^ 2) = N3.frac (57135411198266563408401) (3841572985379252730901009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3841572985379252730901009 - (57135411198266563408401 : Int) * 1) * (3841572985379252730901009 : Int) = (3784437574180986167492608 : Int) * 1 * 3841572985379252730901009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G010082P03LogY ^ 2)) = N3.frac (3784437574180986167492608) (3841572985379252730901009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6299543460474878698049330190588760420630903723771786400478839077041333549754682792477968730275329957919627968101823959781344306740630746324657660241238836624823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3841572985379252730901009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6205850848790696390709426859145939270592102933698868976393724741528282519522234095658320185508676762420270790651916796923247836505708139363782580311773335781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3784437574180986167492608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8315432115800010380852858698802933003226358502122378799827845246640472129472234475272265750378031521594320695253408841629866213295413926772662616649 : Int) * 3841572985379252730901009 * (6205850848790696390709426859145939270592102933698868976393724741528282519522234095658320185508676762420270790651916796923247836505708139363782580311773335781376 : Int) = (8315432115800010380852858698802933003226358502122378799827845246640472129472234475272265750378031521594320695253408841629866213295413926772662616649 : Int) * 6299543460474878698049330190588760420630903723771786400478839077041333549754682792477968730275329957919627968101823959781344306740630746324657660241238836624823 * (3784437574180986167492608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G010082P03LogY) * q11EdgeS003G010082P03LogP6) / ((1 : Rat) - (q11EdgeS003G010082P03LogY ^ 2))) = N3.frac (8315432115800010380852858698802933003226358502122378799827845246640472129472234475272265750378031521594320695253408841629866213295413926772662616649) (6205850848790696390709426859145939270592102933698868976393724741528282519522234095658320185508676762420270790651916796923247836505708139363782580311773335781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6205850848790696390709426859145939270592102933698868976393724741528282519522234095658320185508676762420270790651916796923247836505708139363782580311773335781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3102925424395348195354713429572969635296051466849434488196862370764141259761117047829160092754338381210135395325958398461623918252854069681891290155886667890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8315432115800010380852858698802933003226358502122378799827845246640472129472234475272265750378031521594320695253408841629866213295413926772662616649 : Int) * (3102925424395348195354713429572969635296051466849434488196862370764141259761117047829160092754338381210135395325958398461623918252854069681891290155886667890688 : Int) = (8315432115800010380852858698802933003226358502122378799827845246640472129472234475272265750378031521594320695253408841629866213295413926772662616649 : Int) * 1 * 6205850848790696390709426859145939270592102933698868976393724741528282519522234095658320185508676762420270790651916796923247836505708139363782580311773335781376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G010082P03LogY) * q11EdgeS003G010082P03LogP6) / ((1 : Rat) - (q11EdgeS003G010082P03LogY ^ 2)))) = N3.frac (8315432115800010380852858698802933003226358502122378799827845246640472129472234475272265750378031521594320695253408841629866213295413926772662616649) (3102925424395348195354713429572969635296051466849434488196862370764141259761117047829160092754338381210135395325958398461623918252854069681891290155886667890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G010082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G010082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G010082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G010082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((107560185091 : Int) * 1099511627776 - (860481480727 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G010082P03LogUp - q11EdgeS003G010082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (860481480727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (860481480727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (860481480727 : Int) = (1 : Int) * 1099511627776 * (860481480727 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G010082P03LogUp - q11EdgeS003G010082P03LogDown) / q11EdgeS003G010082P03LogDown) = N3.frac (1) (860481480727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3102925424395348195354713429572969635296051466849434488196862370764141259761117047829160092754338381210135395325958398461623918252854069681891290155886667890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-154759004480281303141181862632787378537669608736831547982573807785453833458981924220032816724002370218393540680158816279300642297388434264 : Int) * 3102925424395348195354713429572969635296051466849434488196862370764141259761117047829160092754338381210135395325958398461623918252854069681891290155886667890688 - (8315432115800010380852858698802933003226358502122378799827845246640472129472234475272265750378031521594320695253408841629866213295413926772662616649 : Int) * 631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095) * (108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080 : Int) = (-26621626886564683069645288160199718101572560512243240750219256877366745012668477787435490356761826090300490782092614861995285288983862206622920085819077187670011 : Int) * 631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095 * 3102925424395348195354713429572969635296051466849434488196862370764141259761117047829160092754338381210135395325958398461623918252854069681891290155886667890688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P03LogY) * q11EdgeS003G010082P03LogP6) / ((1 : Rat) - (q11EdgeS003G010082P03LogY ^ 2))))) = N3.frac (-26621626886564683069645288160199718101572560512243240750219256877366745012668477787435490356761826090300490782092614861995285288983862206622920085819077187670011) (108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G010082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10357130990394324001065728190904039119278125890706082066239374444651121529735479037668285679474052747951005824700216669669803346524228328596705928369143808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26621626886564683069645288160199718101572560512243240750219256877366745012668477787435490356761826090300490782092614861995285288983862206622920085819077187670011 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080) * (10357130990394324001065728190904039119278125890706082066239374444651121529735479037668285679474052747951005824700216669669803346524228328596705928369143808000000000000000000000 : Int) = (11819196107097037408980786490993393661595880287889739233608633576183624416590930247976347964017908493927801371631763807738504322237848786109036548542513457837919667369017482997 : Int) * 108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P03LogY) * q11EdgeS003G010082P03LogP6) / ((1 : Rat) - (q11EdgeS003G010082P03LogY ^ 2))))) + ((q11EdgeS003G010082P03LogK : Rat) * L2.lo)) = N3.frac (11819196107097037408980786490993393661595880287889739233608633576183624416590930247976347964017908493927801371631763807738504322237848786109036548542513457837919667369017482997) (10357130990394324001065728190904039119278125890706082066239374444651121529735479037668285679474052747951005824700216669669803346524228328596705928369143808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3102925424395348195354713429572969635296051466849434488196862370764141259761117047829160092754338381210135395325958398461623918252854069681891290155886667890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-154759004480281303141181862632787378537669608736831547982573807785453833458981924220032816724002370218393540680158816279300642297388434264 : Int) * 3102925424395348195354713429572969635296051466849434488196862370764141259761117047829160092754338381210135395325958398461623918252854069681891290155886667890688 + (8315432115800010380852858698802933003226358502122378799827845246640472129472234475272265750378031521594320695253408841629866213295413926772662616649 : Int) * 631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095) * (108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080 : Int) = (-26621626885982602821539287433540017992656355202017395655070690361378795845403644738372433943492767487774028575581012413327546670069771571692241110944990804504581 : Int) * 631336236878340164294995245741929043830721622211313313168201898850435273024227863639027634617892479175491153165217390973929553782137329095 * 3102925424395348195354713429572969635296051466849434488196862370764141259761117047829160092754338381210135395325958398461623918252854069681891290155886667890688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P03LogY) * q11EdgeS003G010082P03LogP6) / ((1 : Rat) - (q11EdgeS003G010082P03LogY ^ 2))))) = N3.frac (-26621626885982602821539287433540017992656355202017395655070690361378795845403644738372433943492767487774028575581012413327546670069771571692241110944990804504581) (108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (860481480727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26621626885982602821539287433540017992656355202017395655070690361378795845403644738372433943492767487774028575581012413327546670069771571692241110944990804504581 : Int) * 860481480727 + (1 : Int) * 108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080) * (108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080 : Int) = (-26621626885856391633633091412645285356638920740963466931173548467268921422587634521970798350649988899152107497844141056931005668576199009208940901493060539969541 : Int) * 108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080 * 860481480727 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P03LogY) * q11EdgeS003G010082P03LogP6) / ((1 : Rat) - (q11EdgeS003G010082P03LogY ^ 2))))) + ((q11EdgeS003G010082P03LogUp - q11EdgeS003G010082P03LogDown) / q11EdgeS003G010082P03LogDown)) = N3.frac (-26621626885856391633633091412645285356638920740963466931173548467268921422587634521970798350649988899152107497844141056931005668576199009208940901493060539969541) (108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G010082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10357130990394324001065728190904039119278125890706082066239374444651121529735479037668285679474052747951005824700216669669803346524228328596705928369143808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-26621626885856391633633091412645285356638920740963466931173548467268921422587634521970798350649988899152107497844141056931005668576199009208940901493060539969541 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080) * (10357130990394324001065728190904039119278125890706082066239374444651121529735479037668285679474052747951005824700216669669803346524228328596705928369143808000000000000000000000 : Int) = (11819196107164585344107034042650317634546669711961039901706743013437317425419534338802209121844819980028610897192264667165860002520487363122652429375540003608393375551439364363 : Int) * 108602389853837186837414970035053937235361801339730207086890182976744944091639096674020603246401843342354738836408543946156837138849892438866195155456033376174080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P03LogY) * q11EdgeS003G010082P03LogP6) / ((1 : Rat) - (q11EdgeS003G010082P03LogY ^ 2))))) + ((q11EdgeS003G010082P03LogUp - q11EdgeS003G010082P03LogDown) / q11EdgeS003G010082P03LogDown)) + ((q11EdgeS003G010082P03LogK : Rat) * L2.hi)) = N3.frac (11819196107164585344107034042650317634546669711961039901706743013437317425419534338802209121844819980028610897192264667165860002520487363122652429375540003608393375551439364363) (10357130990394324001065728190904039119278125890706082066239374444651121529735479037668285679474052747951005824700216669669803346524228328596705928369143808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10357130990394324001065728190904039119278125890706082066239374444651121529735479037668285679474052747951005824700216669669803346524228328596705928369143808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1254724263193 : Int) * 10357130990394324001065728190904039119278125890706082066239374444651121529735479037668285679474052747951005824700216669669803346524228328596705928369143808000000000000000000000 ≤ (11819196107097037408980786490993393661595880287889739233608633576183624416590930247976347964017908493927801371631763807738504322237848786109036548542513457837919667369017482997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2121484769118444724778099619752082975193017667209309446672966822864081941313237943599847439130774083415452553626518126530706729892695291186811756699140102432883999833872924672 rfl
  have hInt115 : (11819196107097037408980786490993393661595880287889739233608633576183624416590930247976347964017908493927801371631763807738504322237848786109036548542513457837919667369017482997 : Int) * 1099511627776 < ((1254724263193 : Int)+1) * 10357130990394324001065728190904039119278125890706082066239374444651121529735479037668285679474052747951005824700216669669803346524228328596705928369143808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8235646221275879276287628571151956144085108223496772619566407621787039588422241094068438240343278664535553271073698543139096616631533037409894171670003705567116000166127075327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P03LogY) * q11EdgeS003G010082P03LogP6) / ((1 : Rat) - (q11EdgeS003G010082P03LogY ^ 2))))) + ((q11EdgeS003G010082P03LogK : Rat) * L2.lo))) = N3.frac (1254724263193) 1099511627776 := root129_rdn_cert (1254724263193 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10357130990394324001065728190904039119278125890706082066239374444651121529735479037668285679474052747951005824700216669669803346524228328596705928369143808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1254724263201 : Int)-1) * 10357130990394324001065728190904039119278125890706082066239374444651121529735479037668285679474052747951005824700216669669803346524228328596705928369143808000000000000000000000 < (11819196107164585344107034042650317634546669711961039901706743013437317425419534338802209121844819980028610897192264667165860002520487363122652429375540003608393375551439364363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3891307939926270302357125683623282745087491098335356405992680914835854126960034479161338624184685528110990499543800689725852868756231041334926458827248408698377130524895346687 rfl
  have hInt119 : (11819196107164585344107034042650317634546669711961039901706743013437317425419534338802209121844819980028610897192264667165860002520487363122652429375540003608393375551439364363 : Int) * 1099511627776 ≤ (1254724263201 : Int) * 10357130990394324001065728190904039119278125890706082066239374444651121529735479037668285679474052747951005824700216669669803346524228328596705928369143808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6465823050468053698708602507280756374190634792370725660246693529815267402775444558506947055289367219840015325156415979943950477767997287261779469541895399301622869475104653312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P03LogY) * q11EdgeS003G010082P03LogP6) / ((1 : Rat) - (q11EdgeS003G010082P03LogY ^ 2))))) + ((q11EdgeS003G010082P03LogUp - q11EdgeS003G010082P03LogDown) / q11EdgeS003G010082P03LogDown)) + ((q11EdgeS003G010082P03LogK : Rat) * L2.hi))) = N3.frac (1254724263201) 1099511627776 := root129_rup_cert (1254724263201 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G010082P03LogPositive.lo = N3.frac (1254724263193) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G010082P03LogPositive.hi = N3.frac (1254724263201) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1254724263193 : Int) * 1099511627776 = (1254724263193 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P03LogY) * q11EdgeS003G010082P03LogP6) / ((1 : Rat) - (q11EdgeS003G010082P03LogY ^ 2))))) + ((q11EdgeS003G010082P03LogK : Rat) * L2.lo))) = q11EdgeS003G010082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1254724263201 : Int) * 1099511627776 = (1254724263201 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G010082P03LogY * q11EdgeS003G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P03LogY) * q11EdgeS003G010082P03LogP6) / ((1 : Rat) - (q11EdgeS003G010082P03LogY ^ 2))))) + ((q11EdgeS003G010082P03LogUp - q11EdgeS003G010082P03LogDown) / q11EdgeS003G010082P03LogDown)) + ((q11EdgeS003G010082P03LogK : Rat) * L2.hi))) = q11EdgeS003G010082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G010082P03LogValue : QI := ⟨((1254724263193 : Rat) / 1099511627776), ((1254724263201 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G010082P03LogValue_exact : logI q11EdgeS003G010082P03LogArgument = q11EdgeS003G010082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082P03LogArgument q11EdgeS003G010082P03LogK q11EdgeS003G010082P03LogPositive q11EdgeS003G010082P03LogValue q11EdgeS003G010082P03LogK_exact q11EdgeS003G010082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P03LogArgument = N3.frac (19540283566037143666157559256674358921441) (6242077683280175055429888697577626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6242077683280175055429888697577626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6242077683280175055429888697577626562499 rfl
  have hInt7 : (0 : Int) * 6242077683280175055429888697577626562500 < (19540283566037143666157559256674358921441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19540283566037143666157559256674358921440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P03LogPositive.lo = N3.frac (1254724263193) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G010082P03LogPositive.hi = N3.frac (1254724263201) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G010082P03LogValue.lo = N3.frac (1254724263193) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G010082P03LogValue.hi = N3.frac (1254724263201) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1254724263193 : Int) * 1099511627776 = (1254724263193 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G010082P03LogPositive.lo = q11EdgeS003G010082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1254724263201 : Int) * 1099511627776 = (1254724263201 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G010082P03LogPositive.hi = q11EdgeS003G010082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082P03AtanMagnitude : Rat := ((138488287759384544271 : Rat) / 19007307003125000000)
def q11EdgeS003G010082P03AtanReduced : Rat := ((19007307003125000000 : Rat) / 138488287759384544271)
def q11EdgeS003G010082P03AtanRatio : Rat := ((-62459059746884544271 : Rat) / 572960458040663177084)
def q11EdgeS003G010082P03AtanDown : Rat := ((-119858991119 : Rat) / 1099511627776)
def q11EdgeS003G010082P03AtanUp : Rat := ((-59929495559 : Rat) / 549755813888)
def q11EdgeS003G010082P03AtanIndex : Nat := 1
theorem q11EdgeS003G010082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082P03AtanArgument = q11EdgeS003G010082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082P03AtanArgument = N3.frac (138488287759384544271) (19007307003125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19007307003125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19007307003124999999 rfl
  have hInt5 : (0 : Int) * 19007307003125000000 ≤ (138488287759384544271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138488287759384544271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082P03AtanMagnitude = N3.frac (138488287759384544271) (19007307003125000000) := rfl
  have hInt8 : (19007307003125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19007307003125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138488287759384544271 : Int) * 19007307003125000000 = (138488287759384544271 : Int) * 19007307003125000000 := rfl
  have hBridge11 : q11EdgeS003G010082P03AtanArgument = q11EdgeS003G010082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082P03AtanMagnitude = q11EdgeS003G010082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G010082P03AtanMagnitude = N3.frac (138488287759384544271) (19007307003125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19007307003125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19007307003124999999 rfl
  have hInt5 : (1 : Int) * 19007307003125000000 < (138488287759384544271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119480980756259544270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (19007307003125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138488287759384544271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138488287759384544271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 19007307003125000000 * (138488287759384544271 : Int) = (19007307003125000000 : Int) * 1 * (138488287759384544271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082P03AtanMagnitude) = N3.frac (19007307003125000000) (138488287759384544271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082P03AtanReduced = N3.frac (19007307003125000000) (138488287759384544271) := rfl
  have hInt14 : (138488287759384544271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (138488287759384544271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (19007307003125000000 : Int) * 138488287759384544271 = (19007307003125000000 : Int) * 138488287759384544271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082P03AtanMagnitude) = q11EdgeS003G010082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082P03AtanIndex_exact : atIdx q11EdgeS003G010082P03AtanReduced = q11EdgeS003G010082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G010082P03AtanReduced = N3.frac (19007307003125000000) (138488287759384544271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (138488287759384544271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138488287759384544270 rfl
  have hInt12 : (1 : Int) * 138488287759384544271 ≤ (19007307003125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13570168265615455729 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G010082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (138488287759384544271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138488287759384544270 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (19007307003125000000 : Int) * 8 < (3 : Int) * 138488287759384544271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263406407253153632812 rfl
  have hBridge25 : q11EdgeS003G010082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G010082P03AtanIndex]
theorem q11EdgeS003G010082P03AtanRatio_exact : (q11EdgeS003G010082P03AtanReduced - (q11EdgeS003G010082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082P03AtanReduced * ((q11EdgeS003G010082P03AtanIndex : Rat) / 4)) = q11EdgeS003G010082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G010082P03AtanReduced = N3.frac (19007307003125000000) (138488287759384544271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G010082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G010082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G010082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (138488287759384544271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (553953151037538177084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((19007307003125000000 : Int) * 4 - (1 : Int) * 138488287759384544271) * (553953151037538177084 : Int) = (-62459059746884544271 : Int) * 138488287759384544271 * 4 := rfl
  have hBridge16 : (q11EdgeS003G010082P03AtanReduced - ((q11EdgeS003G010082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-62459059746884544271) (553953151037538177084) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (138488287759384544271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138488287759384544271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19007307003125000000 : Int) * (1 : Int) * (138488287759384544271 : Int) = (4751826750781250000 : Int) * 138488287759384544271 * 4 := rfl
  have hBridge22 : (q11EdgeS003G010082P03AtanReduced * ((q11EdgeS003G010082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4751826750781250000) (138488287759384544271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (138488287759384544271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138488287759384544271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 138488287759384544271 + (4751826750781250000 : Int) * 1) * (138488287759384544271 : Int) = (143240114510165794271 : Int) * 1 * 138488287759384544271 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082P03AtanReduced * ((q11EdgeS003G010082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (143240114510165794271) (138488287759384544271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (553953151037538177084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (138488287759384544271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (572960458040663177084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143240114510165794271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-62459059746884544271 : Int) * 138488287759384544271 * (572960458040663177084 : Int) = (-62459059746884544271 : Int) * 553953151037538177084 * (143240114510165794271 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082P03AtanReduced - ((q11EdgeS003G010082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P03AtanReduced * ((q11EdgeS003G010082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-62459059746884544271) (572960458040663177084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082P03AtanRatio = N3.frac (-62459059746884544271) (572960458040663177084) := rfl
  have hInt35 : (572960458040663177084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (572960458040663177084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-62459059746884544271 : Int) * 572960458040663177084 = (-62459059746884544271 : Int) * 572960458040663177084 := rfl
  have hBridge38 : ((q11EdgeS003G010082P03AtanReduced - ((q11EdgeS003G010082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P03AtanReduced * ((q11EdgeS003G010082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082P03AtanDown_exact : rdn q11EdgeS003G010082P03AtanRatio = q11EdgeS003G010082P03AtanDown := by
  have hBridge1 : q11EdgeS003G010082P03AtanRatio = N3.frac (-62459059746884544271) (572960458040663177084) := rfl
  have hInt2 : 0 < (572960458040663177084 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-119858991119 : Int) * 572960458040663177084 ≤ (-62459059746884544271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178556066838335045700 rfl
  have hInt4 : (-62459059746884544271 : Int) * 1099511627776 < ((-119858991119 : Int)+1) * 572960458040663177084 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394404391202328131383 rfl
  have hBridge5 : (rdn q11EdgeS003G010082P03AtanRatio) = N3.frac (-119858991119) 1099511627776 := root129_rdn_cert (-119858991119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-119858991119 : Int) * 1099511627776 = (-119858991119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082P03AtanRatio) = q11EdgeS003G010082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082P03AtanUp_exact : rup q11EdgeS003G010082P03AtanRatio = q11EdgeS003G010082P03AtanUp := by
  have hBridge1 : q11EdgeS003G010082P03AtanRatio = N3.frac (-62459059746884544271) (572960458040663177084) := rfl
  have hInt2 : 0 < (572960458040663177084 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-119858991118 : Int)-1) * 572960458040663177084 < (-62459059746884544271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178556066838335045699 rfl
  have hInt4 : (-62459059746884544271 : Int) * 1099511627776 ≤ (-119858991118 : Int) * 572960458040663177084 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394404391202328131384 rfl
  have hBridge5 : (rup q11EdgeS003G010082P03AtanRatio) = N3.frac (-119858991118) 1099511627776 := root129_rup_cert (-119858991118 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P03AtanUp = N3.frac (-59929495559) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-119858991118 : Int) * 549755813888 = (-59929495559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082P03AtanRatio) = q11EdgeS003G010082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082P03AtanH0 : Rat := ((1273186301855159364385975747959814176681630121354404668737593362947235227446755063833429465848592175209170969490372458697459 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G010082P03AtanH1 : Rat := ((349946094544035310810967422297198149082422189518759988404245446305561853161635582286359551511811501 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G010082P03AtanH2 : Rat := ((173446718112392032352537229780798329379975828314202724491285288322030603699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G010082P03AtanH3 : Rat := ((143364355953290643470106323723860395277186570971775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G010082P03AtanH4 : Rat := ((13168888415992340233918487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G010082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P03AtanP1 : Rat := ((14366177752064520872161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G010082P03AtanP2 : Rat := ((206387063203913610140362151667088416104809921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G010082P03AtanP3 : Rat := ((2964993235713997818649136277617329613715793891985660006490045509281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G010082P03AtanP4 : Rat := ((42595619857936231246773484878337470049695807391746636138164898816624166372935391540026241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G010082P03AtanP5 : Rat := ((611936246338481192515596916800243394637465921062280262014604331043489546862095864895865360398256746010146376801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G010082P03AtanP6 : Rat := ((8791184887829762629708684688492653342893193278062207518176792941824420342933056939142607843336370780610603760218511632538474657136961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G010082P03AtanH6_exact : hsum (-q11EdgeS003G010082P03AtanDown ^ 2) 6 0 = q11EdgeS003G010082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge8 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (-14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082P03AtanH5_exact : hsum (-q11EdgeS003G010082P03AtanDown ^ 2) 5 1 = q11EdgeS003G010082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge8 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (-14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14366177752064520872161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH6)) = q11EdgeS003G010082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P03AtanDown ^ 2) 5 0 q11EdgeS003G010082P03AtanH6 q11EdgeS003G010082P03AtanH5 q11EdgeS003G010082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5187c6bc455efdec : q11EdgeS003G010082P03AtanH4 = N3.frac (13168888415992340233918487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanH4_exact : hsum (-q11EdgeS003G010082P03AtanDown ^ 2) 4 2 = q11EdgeS003G010082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge8 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (-14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P03AtanH4 = N3.frac (13168888415992340233918487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5187c6bc455efdec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14366177752064520872161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14366177752064520872161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH5) = N3.frac (-14366177752064520872161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14366177752064520872161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13168888415992340233918487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH5)) = N3.frac (13168888415992340233918487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13168888415992340233918487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13168888415992340233918487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH5)) = q11EdgeS003G010082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P03AtanDown ^ 2) 4 1 q11EdgeS003G010082P03AtanH5 q11EdgeS003G010082P03AtanH4 q11EdgeS003G010082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d8a2c83293f3b8ae : q11EdgeS003G010082P03AtanH3 = N3.frac (143364355953290643470106323723860395277186570971775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanH3_exact : hsum (-q11EdgeS003G010082P03AtanDown ^ 2) 3 3 = q11EdgeS003G010082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge8 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (-14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P03AtanH3 = N3.frac (143364355953290643470106323723860395277186570971775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d8a2c83293f3b8ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P03AtanH4 = N3.frac (13168888415992340233918487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5187c6bc455efdec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14366177752064520872161 : Int) * (13168888415992340233918487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-189186591781249347436924959293089095535821540407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH4) = N3.frac (-189186591781249347436924959293089095535821540407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-189186591781249347436924959293089095535821540407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143364355953290643470106323723860395277186570971775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH4)) = N3.frac (143364355953290643470106323723860395277186570971775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143364355953290643470106323723860395277186570971775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143364355953290643470106323723860395277186570971775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH4)) = q11EdgeS003G010082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P03AtanDown ^ 2) 3 2 q11EdgeS003G010082P03AtanH4 q11EdgeS003G010082P03AtanH3 q11EdgeS003G010082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dfaa8bc50e8b52d7 : q11EdgeS003G010082P03AtanH2 = N3.frac (173446718112392032352537229780798329379975828314202724491285288322030603699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanH2_exact : hsum (-q11EdgeS003G010082P03AtanDown ^ 2) 2 4 = q11EdgeS003G010082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge8 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (-14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P03AtanH2 = N3.frac (173446718112392032352537229780798329379975828314202724491285288322030603699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dfaa8bc50e8b52d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P03AtanH3 = N3.frac (143364355953290643470106323723860395277186570971775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d8a2c83293f3b8ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14366177752064520872161 : Int) * (143364355953290643470106323723860395277186570971775 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-294228260133603255241844558550120737389015495296710472550745121187750825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH3) = N3.frac (-294228260133603255241844558550120737389015495296710472550745121187750825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-294228260133603255241844558550120737389015495296710472550745121187750825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173446718112392032352537229780798329379975828314202724491285288322030603699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH3)) = N3.frac (173446718112392032352537229780798329379975828314202724491285288322030603699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173446718112392032352537229780798329379975828314202724491285288322030603699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173446718112392032352537229780798329379975828314202724491285288322030603699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH3)) = q11EdgeS003G010082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P03AtanDown ^ 2) 2 3 q11EdgeS003G010082P03AtanH3 q11EdgeS003G010082P03AtanH2 q11EdgeS003G010082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_73a58d54a8ea452c : q11EdgeS003G010082P03AtanH1 = N3.frac (349946094544035310810967422297198149082422189518759988404245446305561853161635582286359551511811501) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanH1_exact : hsum (-q11EdgeS003G010082P03AtanDown ^ 2) 1 5 = q11EdgeS003G010082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge8 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (-14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P03AtanH1 = N3.frac (349946094544035310810967422297198149082422189518759988404245446305561853161635582286359551511811501) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73a58d54a8ea452c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P03AtanH2 = N3.frac (173446718112392032352537229780798329379975828314202724491285288322030603699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dfaa8bc50e8b52d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-14366177752064520872161 : Int) * (173446718112392032352537229780798329379975828314202724491285288322030603699 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2491766382914852784211159220777949827024056670087718637016418985104401592170108467429192832723539 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH2) = N3.frac (-2491766382914852784211159220777949827024056670087718637016418985104401592170108467429192832723539) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2491766382914852784211159220777949827024056670087718637016418985104401592170108467429192832723539 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349946094544035310810967422297198149082422189518759988404245446305561853161635582286359551511811501 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH2)) = N3.frac (349946094544035310810967422297198149082422189518759988404245446305561853161635582286359551511811501) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349946094544035310810967422297198149082422189518759988404245446305561853161635582286359551511811501 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349946094544035310810967422297198149082422189518759988404245446305561853161635582286359551511811501 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH2)) = q11EdgeS003G010082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P03AtanDown ^ 2) 1 4 q11EdgeS003G010082P03AtanH2 q11EdgeS003G010082P03AtanH1 q11EdgeS003G010082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_124ed8882e170bef : q11EdgeS003G010082P03AtanH0 = N3.frac (1273186301855159364385975747959814176681630121354404668737593362947235227446755063833429465848592175209170969490372458697459) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanH0_exact : hsum (-q11EdgeS003G010082P03AtanDown ^ 2) 0 6 = q11EdgeS003G010082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge8 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (-14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P03AtanH0 = N3.frac (1273186301855159364385975747959814176681630121354404668737593362947235227446755063833429465848592175209170969490372458697459) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_124ed8882e170bef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P03AtanH1 = N3.frac (349946094544035310810967422297198149082422189518759988404245446305561853161635582286359551511811501) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73a58d54a8ea452c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-14366177752064520872161 : Int) * (349946094544035310810967422297198149082422189518759988404245446305561853161635582286359551511811501 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5027387797860387493704242181676701111574246096060970113583018540385345451581327508244984025076051351601100636137550523661 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH1) = N3.frac (-5027387797860387493704242181676701111574246096060970113583018540385345451581327508244984025076051351601100636137550523661) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5027387797860387493704242181676701111574246096060970113583018540385345451581327508244984025076051351601100636137550523661 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1273186301855159364385975747959814176681630121354404668737593362947235227446755063833429465848592175209170969490372458697459 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH1)) = N3.frac (1273186301855159364385975747959814176681630121354404668737593362947235227446755063833429465848592175209170969490372458697459) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1273186301855159364385975747959814176681630121354404668737593362947235227446755063833429465848592175209170969490372458697459 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1273186301855159364385975747959814176681630121354404668737593362947235227446755063833429465848592175209170969490372458697459 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P03AtanDown ^ 2)) * q11EdgeS003G010082P03AtanH1)) = q11EdgeS003G010082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P03AtanDown ^ 2) 0 5 q11EdgeS003G010082P03AtanH1 q11EdgeS003G010082P03AtanH0 q11EdgeS003G010082P03AtanH1_exact hBridge33
theorem q11EdgeS003G010082P03AtanP0_exact : (q11EdgeS003G010082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G010082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9ff9c86012a8720a : q11EdgeS003G010082P03AtanP1 = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanP1_exact : (q11EdgeS003G010082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G010082P03AtanP1 = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ff9c86012a8720a
  have hBridge2 : q11EdgeS003G010082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge10 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14366177752064520872161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P03AtanP0 * (q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14366177752064520872161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14366177752064520872161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P03AtanP0 * (q11EdgeS003G010082P03AtanDown ^ 2)) = q11EdgeS003G010082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P03AtanDown ^ 2) 0 q11EdgeS003G010082P03AtanP0 q11EdgeS003G010082P03AtanP1 q11EdgeS003G010082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7e18704d647934d6 : q11EdgeS003G010082P03AtanP2 = N3.frac (206387063203913610140362151667088416104809921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanP2_exact : (q11EdgeS003G010082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G010082P03AtanP2 = N3.frac (206387063203913610140362151667088416104809921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7e18704d647934d6
  have hBridge2 : q11EdgeS003G010082P03AtanP1 = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ff9c86012a8720a
  have hBridge3 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge10 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14366177752064520872161 : Int) * (14366177752064520872161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (206387063203913610140362151667088416104809921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P03AtanP1 * (q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (206387063203913610140362151667088416104809921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206387063203913610140362151667088416104809921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (206387063203913610140362151667088416104809921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P03AtanP1 * (q11EdgeS003G010082P03AtanDown ^ 2)) = q11EdgeS003G010082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P03AtanDown ^ 2) 1 q11EdgeS003G010082P03AtanP1 q11EdgeS003G010082P03AtanP2 q11EdgeS003G010082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0066201927edaa1d : q11EdgeS003G010082P03AtanP3 = N3.frac (2964993235713997818649136277617329613715793891985660006490045509281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanP3_exact : (q11EdgeS003G010082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G010082P03AtanP3 = N3.frac (2964993235713997818649136277617329613715793891985660006490045509281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0066201927edaa1d
  have hBridge2 : q11EdgeS003G010082P03AtanP2 = N3.frac (206387063203913610140362151667088416104809921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7e18704d647934d6
  have hBridge3 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge10 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (206387063203913610140362151667088416104809921 : Int) * (14366177752064520872161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2964993235713997818649136277617329613715793891985660006490045509281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P03AtanP2 * (q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (2964993235713997818649136277617329613715793891985660006490045509281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2964993235713997818649136277617329613715793891985660006490045509281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2964993235713997818649136277617329613715793891985660006490045509281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P03AtanP2 * (q11EdgeS003G010082P03AtanDown ^ 2)) = q11EdgeS003G010082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P03AtanDown ^ 2) 2 q11EdgeS003G010082P03AtanP2 q11EdgeS003G010082P03AtanP3 q11EdgeS003G010082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d53d5d160c6345f0 : q11EdgeS003G010082P03AtanP4 = N3.frac (42595619857936231246773484878337470049695807391746636138164898816624166372935391540026241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanP4_exact : (q11EdgeS003G010082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G010082P03AtanP4 = N3.frac (42595619857936231246773484878337470049695807391746636138164898816624166372935391540026241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d53d5d160c6345f0
  have hBridge2 : q11EdgeS003G010082P03AtanP3 = N3.frac (2964993235713997818649136277617329613715793891985660006490045509281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0066201927edaa1d
  have hBridge3 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge10 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2964993235713997818649136277617329613715793891985660006490045509281 : Int) * (14366177752064520872161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (42595619857936231246773484878337470049695807391746636138164898816624166372935391540026241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P03AtanP3 * (q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (42595619857936231246773484878337470049695807391746636138164898816624166372935391540026241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42595619857936231246773484878337470049695807391746636138164898816624166372935391540026241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (42595619857936231246773484878337470049695807391746636138164898816624166372935391540026241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P03AtanP3 * (q11EdgeS003G010082P03AtanDown ^ 2)) = q11EdgeS003G010082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P03AtanDown ^ 2) 3 q11EdgeS003G010082P03AtanP3 q11EdgeS003G010082P03AtanP4 q11EdgeS003G010082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e6e99a40b73317d : q11EdgeS003G010082P03AtanP5 = N3.frac (611936246338481192515596916800243394637465921062280262014604331043489546862095864895865360398256746010146376801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanP5_exact : (q11EdgeS003G010082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G010082P03AtanP5 = N3.frac (611936246338481192515596916800243394637465921062280262014604331043489546862095864895865360398256746010146376801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e6e99a40b73317d
  have hBridge2 : q11EdgeS003G010082P03AtanP4 = N3.frac (42595619857936231246773484878337470049695807391746636138164898816624166372935391540026241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d53d5d160c6345f0
  have hBridge3 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge10 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42595619857936231246773484878337470049695807391746636138164898816624166372935391540026241 : Int) * (14366177752064520872161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (611936246338481192515596916800243394637465921062280262014604331043489546862095864895865360398256746010146376801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P03AtanP4 * (q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (611936246338481192515596916800243394637465921062280262014604331043489546862095864895865360398256746010146376801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (611936246338481192515596916800243394637465921062280262014604331043489546862095864895865360398256746010146376801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (611936246338481192515596916800243394637465921062280262014604331043489546862095864895865360398256746010146376801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P03AtanP4 * (q11EdgeS003G010082P03AtanDown ^ 2)) = q11EdgeS003G010082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P03AtanDown ^ 2) 4 q11EdgeS003G010082P03AtanP4 q11EdgeS003G010082P03AtanP5 q11EdgeS003G010082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ede2335b183068cc : q11EdgeS003G010082P03AtanP6 = N3.frac (8791184887829762629708684688492653342893193278062207518176792941824420342933056939142607843336370780610603760218511632538474657136961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanP6_exact : (q11EdgeS003G010082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G010082P03AtanP6 = N3.frac (8791184887829762629708684688492653342893193278062207518176792941824420342933056939142607843336370780610603760218511632538474657136961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ede2335b183068cc
  have hBridge2 : q11EdgeS003G010082P03AtanP5 = N3.frac (611936246338481192515596916800243394637465921062280262014604331043489546862095864895865360398256746010146376801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e6e99a40b73317d
  have hBridge3 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-119858991119 : Int) * (-119858991119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14366177752064520872161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P03AtanDown ^ 2) = (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanDown) := pow_two q11EdgeS003G010082P03AtanDown
  have hBridge10 : (q11EdgeS003G010082P03AtanDown ^ 2) = N3.frac (14366177752064520872161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (611936246338481192515596916800243394637465921062280262014604331043489546862095864895865360398256746010146376801 : Int) * (14366177752064520872161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8791184887829762629708684688492653342893193278062207518176792941824420342933056939142607843336370780610603760218511632538474657136961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P03AtanP5 * (q11EdgeS003G010082P03AtanDown ^ 2)) = N3.frac (8791184887829762629708684688492653342893193278062207518176792941824420342933056939142607843336370780610603760218511632538474657136961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8791184887829762629708684688492653342893193278062207518176792941824420342933056939142607843336370780610603760218511632538474657136961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8791184887829762629708684688492653342893193278062207518176792941824420342933056939142607843336370780610603760218511632538474657136961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P03AtanP5 * (q11EdgeS003G010082P03AtanDown ^ 2)) = q11EdgeS003G010082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P03AtanDown ^ 2) 5 q11EdgeS003G010082P03AtanP5 q11EdgeS003G010082P03AtanP6 q11EdgeS003G010082P03AtanP5_exact hBridge19
def q11EdgeS003G010082P03AtanSeries : QI := ⟨((-2398311448919294583489969949733053831754462243666316618498878497241806352752424325417572517133397105578716427549970047843699754195462167280259120253935372799553 : Rat) / (6435 * 2 ^ 520)), ((-2398311448898162966042804623939197303570344358392487034345097407343861497333511883547541798523903522800103592444920893062975176571778770603660870415308402651583 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G010082P03AtanShifted : QI := ⟨((287308832044046588016098509008736393590611706414648774357538848358780208020957688339713423038838587605976556725072703797931196356014507584957633036449301281831042994146897807 : Rat) / (613689422607421875 * 2 ^ 520)), ((287308832046061856102659740501427147689506437642134273692533155500500696161861715728275595832671128067900299629040142957515573586419130234919784547775628295886668325267705969 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G010082P03AtanPositive : QI := ⟨((3021458736305437705322050063479344060443269678633855234577150034024158897293095663215810968124455636430196389799224584815374314336399740537523611449169363724611177350753152911 : Rat) / (613689422607421875 * 2 ^ 520)), ((3021458736307452973419143429252940651008931847710883534184401386949022946394162180581222451408220217272457054225250620600591669472984787715957919483432076990815887219392778353 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G010082P03AtanValue : QI := ⟨((1577139506963 : Rat) / 1099511627776), ((788569753483 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fcad77d50b49ae4f : q11EdgeS003G010082P03AtanSeries.lo = N3.frac (-2398311448919294583489969949733053831754462243666316618498878497241806352752424325417572517133397105578716427549970047843699754195462167280259120253935372799553) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec58be1ffeed7f1f : q11EdgeS003G010082P03AtanSeries.hi = N3.frac (-2398311448898162966042804623939197303570344358392487034345097407343861497333511883547541798523903522800103592444920893062975176571778770603660870415308402651583) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanSeries_exact : atser q11EdgeS003G010082P03AtanRatio = q11EdgeS003G010082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082P03AtanRatio q11EdgeS003G010082P03AtanDown q11EdgeS003G010082P03AtanUp q11EdgeS003G010082P03AtanH0 q11EdgeS003G010082P03AtanP6 q11EdgeS003G010082P03AtanSeries
    q11EdgeS003G010082P03AtanDown_exact q11EdgeS003G010082P03AtanUp_exact q11EdgeS003G010082P03AtanH0_exact q11EdgeS003G010082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P03AtanDown = N3.frac (-119858991119) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082P03AtanUp = N3.frac (-59929495559) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G010082P03AtanH0 = N3.frac (1273186301855159364385975747959814176681630121354404668737593362947235227446755063833429465848592175209170969490372458697459) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_124ed8882e170bef
  have hBridge7 : q11EdgeS003G010082P03AtanP6 = N3.frac (8791184887829762629708684688492653342893193278062207518176792941824420342933056939142607843336370780610603760218511632538474657136961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ede2335b183068cc
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-119858991119 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119858991118 rfl
  have hBridge11 : q11EdgeS003G010082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-119858991119 : Int) * (1273186301855159364385975747959814176681630121354404668737593362947235227446755063833429465848592175209170969490372458697459 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-152602825646889999480268352062864749771773801605860481441751339830926010792144560241379300442459323327048915199499172483020932588866621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanH0) = N3.frac (-152602825646889999480268352062864749771773801605860481441751339830926010792144560241379300442459323327048915199499172483020932588866621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G010082P03AtanDown) = N3.frac (119858991119) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-119858991119) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (119858991119 : Int) * (8791184887829762629708684688492653342893193278062207518176792941824420342933056939142607843336370780610603760218511632538474657136961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1053702551395874530218131323635212218522580914880808628450687256286035081540936206080215156968953808722897453493258591263827225355585578465649359 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G010082P03AtanDown) * q11EdgeS003G010082P03AtanP6) = N3.frac (1053702551395874530218131323635212218522580914880808628450687256286035081540936206080215156968953808722897453493258591263827225355585578465649359) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1053702551395874530218131323635212218522580914880808628450687256286035081540936206080215156968953808722897453493258591263827225355585578465649359 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1053702551395874530218131323635212218522580914880808628450687256286035081540936206080215156968953808722897453493258591263827225355585578465649359 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G010082P03AtanDown) * q11EdgeS003G010082P03AtanP6) / (13 : Rat)) = N3.frac (1053702551395874530218131323635212218522580914880808628450687256286035081540936206080215156968953808722897453493258591263827225355585578465649359) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-152602825646889999480268352062864749771773801605860481441751339830926010792144560241379300442459323327048915199499172483020932588866621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1053702551395874530218131323635212218522580914880808628450687256286035081540936206080215156968953808722897453493258591263827225355585578465649359 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2398311448919294583489969949733053831754462243666316618498878497241806352752424325417572517133397105578716427549970047843699754195462167280259120253935372799553 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanH0) - (((-q11EdgeS003G010082P03AtanDown) * q11EdgeS003G010082P03AtanP6) / (13 : Rat))) = N3.frac (-2398311448919294583489969949733053831754462243666316618498878497241806352752424325417572517133397105578716427549970047843699754195462167280259120253935372799553) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-152602825646889999480268352062864749771773801605860481441751339830926010792144560241379300442459323327048915199499172483020932588866621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1053702551395874530218131323635212218522580914880808628450687256286035081540936206080215156968953808722897453493258591263827225355585578465649359 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2398311448918251417964088033948137881744063383569979263393146496699640172368701150686846990289377692573317163279334379364741428190110978327157090531254379934143 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanH0) + (((-q11EdgeS003G010082P03AtanDown) * q11EdgeS003G010082P03AtanP6) / (13 : Rat))) = N3.frac (-2398311448918251417964088033948137881744063383569979263393146496699640172368701150686846990289377692573317163279334379364741428190110978327157090531254379934143) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-59929495559 : Int) * 1099511627776 - (-119858991119 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G010082P03AtanUp - q11EdgeS003G010082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-2398311448918251417964088033948137881744063383569979263393146496699640172368701150686846990289377692573317163279334379364741428190110978327157090531254379934143 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2398311448898162966042804623939197303570344358392487034345097407343861497333511883547541798523903522800103592444920893062975176571778770603660870415308402651583 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanH0) + (((-q11EdgeS003G010082P03AtanDown) * q11EdgeS003G010082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P03AtanUp - q11EdgeS003G010082P03AtanDown)) = N3.frac (-2398311448898162966042804623939197303570344358392487034345097407343861497333511883547541798523903522800103592444920893062975176571778770603660870415308402651583) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G010082P03AtanSeries.lo = N3.frac (-2398311448919294583489969949733053831754462243666316618498878497241806352752424325417572517133397105578716427549970047843699754195462167280259120253935372799553) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcad77d50b49ae4f
  have hBridge53 : q11EdgeS003G010082P03AtanSeries.hi = N3.frac (-2398311448898162966042804623939197303570344358392487034345097407343861497333511883547541798523903522800103592444920893062975176571778770603660870415308402651583) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec58be1ffeed7f1f
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-2398311448919294583489969949733053831754462243666316618498878497241806352752424325417572517133397105578716427549970047843699754195462167280259120253935372799553 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2398311448919294583489969949733053831754462243666316618498878497241806352752424325417572517133397105578716427549970047843699754195462167280259120253935372799553 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanH0) - (((-q11EdgeS003G010082P03AtanDown) * q11EdgeS003G010082P03AtanP6) / (13 : Rat))) = q11EdgeS003G010082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-2398311448898162966042804623939197303570344358392487034345097407343861497333511883547541798523903522800103592444920893062975176571778770603660870415308402651583 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2398311448898162966042804623939197303570344358392487034345097407343861497333511883547541798523903522800103592444920893062975176571778770603660870415308402651583 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G010082P03AtanDown * q11EdgeS003G010082P03AtanH0) + (((-q11EdgeS003G010082P03AtanDown) * q11EdgeS003G010082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P03AtanUp - q11EdgeS003G010082P03AtanDown)) = q11EdgeS003G010082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2c905c5ac62db085 : q11EdgeS003G010082P03AtanShifted.lo = N3.frac (287308832044046588016098509008736393590611706414648774357538848358780208020957688339713423038838587605976556725072703797931196356014507584957633036449301281831042994146897807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7697210b19cfe717 : q11EdgeS003G010082P03AtanShifted.hi = N3.frac (287308832046061856102659740501427147689506437642134273692533155500500696161861715728275595832671128067900299629040142957515573586419130234919784547775628295886668325267705969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanShifted_exact : atanS q11EdgeS003G010082P03AtanReduced = q11EdgeS003G010082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082P03AtanReduced q11EdgeS003G010082P03AtanRatio q11EdgeS003G010082P03AtanIndex q11EdgeS003G010082P03AtanSeries q11EdgeS003G010082P03AtanShifted
    q11EdgeS003G010082P03AtanIndex_exact q11EdgeS003G010082P03AtanRatio_exact q11EdgeS003G010082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G010082P03AtanSeries.lo = N3.frac (-2398311448919294583489969949733053831754462243666316618498878497241806352752424325417572517133397105578716427549970047843699754195462167280259120253935372799553) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcad77d50b49ae4f
  have hBridge9 : q11EdgeS003G010082P03AtanSeries.hi = N3.frac (-2398311448898162966042804623939197303570344358392487034345097407343861497333511883547541798523903522800103592444920893062975176571778770603660870415308402651583) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec58be1ffeed7f1f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2398311448919294583489969949733053831754462243666316618498878497241806352752424325417572517133397105578716427549970047843699754195462167280259120253935372799553 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (287308832044046588016098509008736393590611706414648774357538848358780208020957688339713423038838587605976556725072703797931196356014507584957633036449301281831042994146897807 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G010082P03AtanSeries.lo) = N3.frac (287308832044046588016098509008736393590611706414648774357538848358780208020957688339713423038838587605976556725072703797931196356014507584957633036449301281831042994146897807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2398311448898162966042804623939197303570344358392487034345097407343861497333511883547541798523903522800103592444920893062975176571778770603660870415308402651583 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (287308832046061856102659740501427147689506437642134273692533155500500696161861715728275595832671128067900299629040142957515573586419130234919784547775628295886668325267705969 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G010082P03AtanSeries.hi) = N3.frac (287308832046061856102659740501427147689506437642134273692533155500500696161861715728275595832671128067900299629040142957515573586419130234919784547775628295886668325267705969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G010082P03AtanShifted.lo = N3.frac (287308832044046588016098509008736393590611706414648774357538848358780208020957688339713423038838587605976556725072703797931196356014507584957633036449301281831042994146897807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c905c5ac62db085
  have hBridge21 : q11EdgeS003G010082P03AtanShifted.hi = N3.frac (287308832046061856102659740501427147689506437642134273692533155500500696161861715728275595832671128067900299629040142957515573586419130234919784547775628295886668325267705969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7697210b19cfe717
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (287308832044046588016098509008736393590611706414648774357538848358780208020957688339713423038838587605976556725072703797931196356014507584957633036449301281831042994146897807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (287308832044046588016098509008736393590611706414648774357538848358780208020957688339713423038838587605976556725072703797931196356014507584957633036449301281831042994146897807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G010082P03AtanSeries.lo) = q11EdgeS003G010082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (287308832046061856102659740501427147689506437642134273692533155500500696161861715728275595832671128067900299629040142957515573586419130234919784547775628295886668325267705969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (287308832046061856102659740501427147689506437642134273692533155500500696161861715728275595832671128067900299629040142957515573586419130234919784547775628295886668325267705969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G010082P03AtanSeries.hi) = q11EdgeS003G010082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G010082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_775b969ddc54ac78 : q11EdgeS003G010082P03AtanPositive.lo = N3.frac (3021458736305437705322050063479344060443269678633855234577150034024158897293095663215810968124455636430196389799224584815374314336399740537523611449169363724611177350753152911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81fe903561f056e3 : q11EdgeS003G010082P03AtanPositive.hi = N3.frac (3021458736307452973419143429252940651008931847710883534184401386949022946394162180581222451408220217272457054225250620600591669472984787715957919483432076990815887219392778353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P03AtanPositive_exact : atanP q11EdgeS003G010082P03AtanMagnitude = q11EdgeS003G010082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082P03AtanMagnitude q11EdgeS003G010082P03AtanReduced q11EdgeS003G010082P03AtanShifted q11EdgeS003G010082P03AtanPositive
    q11EdgeS003G010082P03AtanReduced_exact q11EdgeS003G010082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P03AtanMagnitude = N3.frac (138488287759384544271) (19007307003125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19007307003125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19007307003124999999 rfl
  have hInt7 : (1 : Int) * 19007307003125000000 < (138488287759384544271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119480980756259544270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082P03AtanShifted.lo = N3.frac (287308832044046588016098509008736393590611706414648774357538848358780208020957688339713423038838587605976556725072703797931196356014507584957633036449301281831042994146897807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c905c5ac62db085
  have hBridge24 : q11EdgeS003G010082P03AtanShifted.hi = N3.frac (287308832046061856102659740501427147689506437642134273692533155500500696161861715728275595832671128067900299629040142957515573586419130234919784547775628295886668325267705969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7697210b19cfe717
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (287308832046061856102659740501427147689506437642134273692533155500500696161861715728275595832671128067900299629040142957515573586419130234919784547775628295886668325267705969 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3021458736305437705322050063479344060443269678633855234577150034024158897293095663215810968124455636430196389799224584815374314336399740537523611449169363724611177350753152911 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P03AtanShifted.hi) = N3.frac (3021458736305437705322050063479344060443269678633855234577150034024158897293095663215810968124455636430196389799224584815374314336399740537523611449169363724611177350753152911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (287308832044046588016098509008736393590611706414648774357538848358780208020957688339713423038838587605976556725072703797931196356014507584957633036449301281831042994146897807 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3021458736307452973419143429252940651008931847710883534184401386949022946394162180581222451408220217272457054225250620600591669472984787715957919483432076990815887219392778353 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P03AtanShifted.lo) = N3.frac (3021458736307452973419143429252940651008931847710883534184401386949022946394162180581222451408220217272457054225250620600591669472984787715957919483432076990815887219392778353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082P03AtanPositive.lo = N3.frac (3021458736305437705322050063479344060443269678633855234577150034024158897293095663215810968124455636430196389799224584815374314336399740537523611449169363724611177350753152911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_775b969ddc54ac78
  have hBridge46 : q11EdgeS003G010082P03AtanPositive.hi = N3.frac (3021458736307452973419143429252940651008931847710883534184401386949022946394162180581222451408220217272457054225250620600591669472984787715957919483432076990815887219392778353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81fe903561f056e3
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (3021458736305437705322050063479344060443269678633855234577150034024158897293095663215810968124455636430196389799224584815374314336399740537523611449169363724611177350753152911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3021458736305437705322050063479344060443269678633855234577150034024158897293095663215810968124455636430196389799224584815374314336399740537523611449169363724611177350753152911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P03AtanShifted.hi) = q11EdgeS003G010082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (3021458736307452973419143429252940651008931847710883534184401386949022946394162180581222451408220217272457054225250620600591669472984787715957919483432076990815887219392778353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3021458736307452973419143429252940651008931847710883534184401386949022946394162180581222451408220217272457054225250620600591669472984787715957919483432076990815887219392778353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P03AtanShifted.lo) = q11EdgeS003G010082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082P03AtanValue_exact : atanI q11EdgeS003G010082P03AtanArgument = q11EdgeS003G010082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082P03AtanArgument q11EdgeS003G010082P03AtanMagnitude q11EdgeS003G010082P03AtanPositive q11EdgeS003G010082P03AtanValue
    q11EdgeS003G010082P03AtanMagnitude_exact q11EdgeS003G010082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P03AtanArgument = N3.frac (138488287759384544271) (19007307003125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19007307003125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19007307003124999999 rfl
  have hInt7 : (0 : Int) * 19007307003125000000 ≤ (138488287759384544271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138488287759384544271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P03AtanPositive.lo = N3.frac (3021458736305437705322050063479344060443269678633855234577150034024158897293095663215810968124455636430196389799224584815374314336399740537523611449169363724611177350753152911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_775b969ddc54ac78
  have hBridge10 : q11EdgeS003G010082P03AtanPositive.hi = N3.frac (3021458736307452973419143429252940651008931847710883534184401386949022946394162180581222451408220217272457054225250620600591669472984787715957919483432076990815887219392778353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81fe903561f056e3
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1577139506963 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (3021458736305437705322050063479344060443269678633855234577150034024158897293095663215810968124455636430196389799224584815374314336399740537523611449169363724611177350753152911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2019465653472910719402318779964905732463787080499687673966566824420384664266722517490944375965225798130662801628245935303449020368921897663485329140497673610422456737842855936 rfl
  have hInt13 : (3021458736305437705322050063479344060443269678633855234577150034024158897293095663215810968124455636430196389799224584815374314336399740537523611449169363724611177350753152911 : Int) * 1099511627776 < ((1577139506963 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86961202708256573951168789943654321987622076129024518065931170949477433719685558576439928446493526995932779607838970390982284218355352766331578363265782389577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G010082P03AtanPositive.lo) = N3.frac (1577139506963) 1099511627776 := root129_rdn_cert (1577139506963 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1577139506966 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (3021458736307452973419143429252940651008931847710883534184401386949022946394162180581222451408220217272457054225250620600591669472984787715957919483432076990815887219392778353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22422646950744748673096414962801756747285997228619837497100084296696514388857350730783762190155382632654984316836588106686444216429346640242157480060918916188161206206332927 rfl
  have hInt17 : (3021458736307452973419143429252940651008931847710883534184401386949022946394162180581222451408220217272457054225250620600591669472984787715957919483432076990815887219392778353 : Int) * 1099511627776 ≤ (1577139506966 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2084004209230422544680391154945758297704123159400092354535397911073165583597550725336600542221563942493940596919248317587744860370847903789574750023702537083811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G010082P03AtanPositive.hi) = N3.frac (1577139506966) 1099511627776 := root129_rup_cert (1577139506966 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082P03AtanValue.lo = N3.frac (1577139506963) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G010082P03AtanValue.hi = N3.frac (788569753483) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1577139506963 : Int) * 1099511627776 = (1577139506963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082P03AtanPositive.lo) = q11EdgeS003G010082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1577139506966 : Int) * 549755813888 = (788569753483 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082P03AtanPositive.hi) = q11EdgeS003G010082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082P03 : EV := ⟨⟨((-112047289965 : Rat) / 274877906944), ((-112047289963 : Rat) / 274877906944)⟩, ⟨((1254724263193 : Rat) / 2199023255552), ((1254724263201 : Rat) / 2199023255552)⟩, ⟨((1577139506963 : Rat) / 1099511627776), ((788569753483 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G010082P03AtU_exact : edge q11EdgeS003G010082P03U q11EdgeS003G010082Y = q11EdgeS003G010082P03 := by
  refine q11Edge082_exact q11EdgeS003G010082P03U q11EdgeS003G010082Y q11EdgeS003G010082P03LogArgument q11EdgeS003G010082P03AtanArgument q11EdgeS003G010082P03LogValue q11EdgeS003G010082P03AtanValue q11EdgeS003G010082P03
    q11EdgeS003G010082P03LogArgument_exact q11EdgeS003G010082P03AtanArgument_exact q11EdgeS003G010082P03LogValue_exact q11EdgeS003G010082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P03U = N3.frac (138488287759384544271) (79006820485830051250) := rfl
  have hBridge5 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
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
  have hInt17 : 0 < (79006820485830051250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79006820485830051249 rfl
  have hInt18 : (0 : Int) * 79006820485830051250 ≤ (138488287759384544271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138488287759384544271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082P03LogValue.lo = N3.frac (1254724263193) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G010082P03LogValue.hi = N3.frac (1254724263201) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1254724263193 : Int) * (2199023255552 : Int) = (1254724263193 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.lo) = N3.frac (1254724263193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1254724263201 : Int) * (2199023255552 : Int) = (1254724263201 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.hi) = N3.frac (1254724263201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082P03AtanValue.lo = N3.frac (1577139506963) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G010082P03AtanValue.hi = N3.frac (788569753483) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1254724263193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-944298992359 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.lo) - (1 : Rat)) = N3.frac (-944298992359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79006820485830051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (138488287759384544271 : Int) * (-944298992359 : Int) * (173737835595562445584770007040000 : Int) = (-130774350584710059001103726225289 : Int) * 79006820485830051250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.lo) - (1 : Rat))) = N3.frac (-130774350584710059001103726225289) (173737835595562445584770007040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (1577139506963 : Int) * (2171722944944530569809625088 : Int) = (749429369890073490006484375 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082P03AtanValue.lo) = N3.frac (749429369890073490006484375) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130774350584710059001103726225289 : Int) * 2171722944944530569809625088 + (749429369890073490006484375 : Int) * 173737835595562445584770007040000) * (173737835595562445584770007040000 : Int) = (-70820000993504179800584976225289 : Int) * 173737835595562445584770007040000 * 2171722944944530569809625088 := rfl
  have hBridge57 : ((q11EdgeS003G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P03AtanValue.lo)) = N3.frac (-70820000993504179800584976225289) (173737835595562445584770007040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1254724263201 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-944298992351 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.hi) - (1 : Rat)) = N3.frac (-944298992351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79006820485830051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5990959848122842951198965760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (138488287759384544271 : Int) * (-944298992351 : Int) * (5990959848122842951198965760000 : Int) = (-4509460364951798368932022409349 : Int) * 79006820485830051250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.hi) - (1 : Rat))) = N3.frac (-4509460364951798368932022409349) (5990959848122842951198965760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (788569753483 : Int) * (1085861472472265284904812544 : Int) = (374714684945749519015859375 : Int) * 63205456388664041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082P03AtanValue.hi) = N3.frac (374714684945749519015859375) (1085861472472265284904812544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5990959848122842951198965760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4509460364951798368932022409349 : Int) * 1085861472472265284904812544 + (374714684945749519015859375 : Int) * 5990959848122842951198965760000) * (173737835595562445584770007040000 : Int) = (-70820000992282229656491149871121 : Int) * 5990959848122842951198965760000 * 1085861472472265284904812544 := rfl
  have hBridge77 : ((q11EdgeS003G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P03AtanValue.hi)) = N3.frac (-70820000992282229656491149871121) (173737835595562445584770007040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (173737835595562445584770007040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-448189159860 : Int) * 173737835595562445584770007040000 ≤ (-70820000993504179800584976225289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4217296004069580106116928372736 rfl
  have hInt80 : (-70820000993504179800584976225289 : Int) * 1099511627776 < ((-448189159860 : Int)+1) * 173737835595562445584770007040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169520539591492865478653078667263 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P03AtanValue.lo))) = N3.frac (-448189159860) 1099511627776 := root129_rdn_cert (-448189159860 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173737835595562445584770007040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-448189159852 : Int)-1) * 173737835595562445584770007040000 < (-70820000992282229656491149871121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131600838828853228156272041263103 rfl
  have hInt84 : (-70820000992282229656491149871121 : Int) * 1099511627776 ≤ (-448189159852 : Int) * 173737835595562445584770007040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42136996766709217428497965776896 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P03AtanValue.hi))) = N3.frac (-448189159852) 1099511627776 := root129_rup_cert (-448189159852 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082P03.g.lo = N3.frac (-112047289965) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-448189159860 : Int) * 274877906944 = (-112047289965 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P03AtanValue.lo))) = q11EdgeS003G010082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082P03.g.hi = N3.frac (-112047289963) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-448189159852 : Int) * 274877906944 = (-112047289963 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P03AtanValue.hi))) = q11EdgeS003G010082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082P03.l.lo = N3.frac (1254724263193) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1254724263193 : Int) * 2199023255552 = (1254724263193 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.lo) = q11EdgeS003G010082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082P03.l.hi = N3.frac (1254724263201) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1254724263201 : Int) * 2199023255552 = (1254724263201 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P03LogValue.hi) = q11EdgeS003G010082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082P03.a.lo = N3.frac (1577139506963) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1577139506963 : Int) * 1099511627776 = (1577139506963 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G010082P03AtanValue.lo = q11EdgeS003G010082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082P03.a.hi = N3.frac (788569753483) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (788569753483 : Int) * 549755813888 = (788569753483 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G010082P03AtanValue.hi = q11EdgeS003G010082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082P03_exact : edge (q11EdgeS003G010082X - pinnedEdge 3) q11EdgeS003G010082Y = q11EdgeS003G010082P03 := by
  rw [q11EdgeS003G010082P03U_exact]
  exact q11EdgeS003G010082P03AtU_exact

end Li2Lean.P0.Q11Data
end
