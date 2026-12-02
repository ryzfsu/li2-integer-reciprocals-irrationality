/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G034.Coordinates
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
def q11EdgeS002G034082P01U : Rat := ((316770080905216739143 : Rat) / 157461289213220222500)
def q11EdgeS002G034082P01LogArgument : Rat := ((101335803182173834947665890204686108374449 : Rat) / 24794057600689383196896468282949506250000)
def q11EdgeS002G034082P01AtanArgument : Rat := ((45252868700745248449 : Rat) / 4500609993750000000)
theorem q11EdgeS002G034082P01U_exact : q11EdgeS002G034082X - pinnedEdge 1 = q11EdgeS002G034082P01U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 32 - (12 : Int) * 314922578426440445000) * (157461289213220222500 : Int) = (316770080905216739143 : Int) * 314922578426440445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G034082X - pinnedEdge 1) = N3.frac (316770080905216739143) (157461289213220222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082P01U = N3.frac (316770080905216739143) (157461289213220222500) := rfl
  have hInt9 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (316770080905216739143 : Int) * 157461289213220222500 = (316770080905216739143 : Int) * 157461289213220222500 := rfl
  have hBridge12 : (q11EdgeS002G034082X - pinnedEdge 1) = q11EdgeS002G034082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082P01LogArgument_exact : q11EdgeS002G034082P01U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082P01LogArgument := by
  have hBridge1 : q11EdgeS002G034082P01U = N3.frac (316770080905216739143) (157461289213220222500) := rfl
  have hInt2 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316770080905216739143 : Int) * (316770080905216739143 : Int) * (24794057600689383196896468282949506250000 : Int) = (100343284156697558570751827704686108374449 : Int) * 157461289213220222500 * 157461289213220222500 := rfl
  have hBridge6 : (q11EdgeS002G034082P01U * q11EdgeS002G034082P01U) = N3.frac (100343284156697558570751827704686108374449) (24794057600689383196896468282949506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01U ^ 2) = (q11EdgeS002G034082P01U * q11EdgeS002G034082P01U) := pow_two q11EdgeS002G034082P01U
  have hBridge8 : (q11EdgeS002G034082P01U ^ 2) = N3.frac (100343284156697558570751827704686108374449) (24794057600689383196896468282949506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt10 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12601707982500000 : Int) * (12601707982500000 : Int) * (3967049216110301311503434925271921 : Int) = (158803044076204220306250000000000 : Int) * 62984515685288089 * 62984515685288089 := rfl
  have hBridge14 : (q11EdgeS002G034082Y * q11EdgeS002G034082Y) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G034082Y ^ 2) = (q11EdgeS002G034082Y * q11EdgeS002G034082Y) := pow_two q11EdgeS002G034082Y
  have hBridge16 : (q11EdgeS002G034082Y ^ 2) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := hBridge15.trans hBridge14
  have hInt17 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100343284156697558570751827704686108374449 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 24794057600689383196896468282949506250000) * (24794057600689383196896468282949506250000 : Int) = (101335803182173834947665890204686108374449 : Int) * 24794057600689383196896468282949506250000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082P01U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (101335803182173834947665890204686108374449) (24794057600689383196896468282949506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082P01LogArgument = N3.frac (101335803182173834947665890204686108374449) (24794057600689383196896468282949506250000) := rfl
  have hInt23 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101335803182173834947665890204686108374449 : Int) * 24794057600689383196896468282949506250000 = (101335803182173834947665890204686108374449 : Int) * 24794057600689383196896468282949506250000 := rfl
  have hBridge26 : ((q11EdgeS002G034082P01U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082P01AtanArgument_exact : q11EdgeS002G034082P01U / q11EdgeS002G034082Y = q11EdgeS002G034082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G034082P01U = N3.frac (316770080905216739143) (157461289213220222500) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4500609993750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (316770080905216739143 : Int) * 62984515685288089 * (4500609993750000000 : Int) = (45252868700745248449 : Int) * 157461289213220222500 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082P01U / q11EdgeS002G034082Y) = N3.frac (45252868700745248449) (4500609993750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082P01AtanArgument = N3.frac (45252868700745248449) (4500609993750000000) := rfl
  have hInt10 : (4500609993750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4500609993750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45252868700745248449 : Int) * 4500609993750000000 = (45252868700745248449 : Int) * 4500609993750000000 := rfl
  have hBridge13 : (q11EdgeS002G034082P01U / q11EdgeS002G034082Y) = q11EdgeS002G034082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082P01LogK : Int := 2
def q11EdgeS002G034082P01LogDown : Rat := ((35107925261 : Rat) / 34359738368)
def q11EdgeS002G034082P01LogUp : Rat := ((1123453608353 : Rat) / 1099511627776)
def q11EdgeS002G034082P01LogY : Rat := ((748186893 : Rat) / 69467663629)
theorem q11EdgeS002G034082P01LogK_exact : logRed q11EdgeS002G034082P01LogArgument = q11EdgeS002G034082P01LogK := by
  have hBridge1 : q11EdgeS002G034082P01LogArgument = N3.frac (101335803182173834947665890204686108374449) (24794057600689383196896468282949506250000) := rfl
  have hInt2 : (24794057600689383196896468282949506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4679819031538125660810534736490920198049 : Int) * 101335803182173834947665890204686108374449 + (-19126890319676966145075273462824785707685 : Int) * 24794057600689383196896468282949506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082P01LogArgument.num = (101335803182173834947665890204686108374449 : Int) ∧ q11EdgeS002G034082P01LogArgument.den = (24794057600689383196896468282949506250000 : Nat) := N3.canonical hInt2 (4679819031538125660810534736490920198049) (-19126890319676966145075273462824785707685) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 101335803182173834947665890204686108374449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (101335803182173834947665890204686108374449 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 101335803182173834947665890204686108374449 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24794057600689383196896468282949506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24794057600689383196896468282949506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24794057600689383196896468282949506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101335803182173834947665890204686108374449 : Int) * 1 * (99176230402757532787585873131798025000000 : Int) = (101335803182173834947665890204686108374449 : Int) * 24794057600689383196896468282949506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082P01LogArgument / pow2z (2 : Int)) = N3.frac (101335803182173834947665890204686108374449) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (101335803182173834947665890204686108374449 : Int) * 3 ≤ (4 : Int) * 99176230402757532787585873131798025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92697512064508626307345821913133774876653 rfl
  have hBridge42 : (q11EdgeS002G034082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt45 : (2 : Int) * 99176230402757532787585873131798025000000 ≤ (101335803182173834947665890204686108374449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105654948741006439267825924350462275123347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G034082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G034082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 101335803182173834947665890204686108374449 : Int) - (Nat.log2 24794057600689383196896468282949506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G034082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G034082P01LogDown_exact : rdn (q11EdgeS002G034082P01LogArgument / pow2z q11EdgeS002G034082P01LogK) = q11EdgeS002G034082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G034082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P01LogArgument = N3.frac (101335803182173834947665890204686108374449) (24794057600689383196896468282949506250000) := rfl
  have hInt10 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101335803182173834947665890204686108374449 : Int) * 1 * (99176230402757532787585873131798025000000 : Int) = (101335803182173834947665890204686108374449 : Int) * 24794057600689383196896468282949506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P01LogArgument / pow2z q11EdgeS002G034082P01LogK) = N3.frac (101335803182173834947665890204686108374449) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99176230402757532787585873131798025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1123453608352 : Int) * 99176230402757532787585873131798025000000 ≤ (101335803182173834947665890204686108374449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93037468342180389767538786008060517095424 rfl
  have hInt18 : (101335803182173834947665890204686108374449 : Int) * 1099511627776 < ((1123453608352 : Int)+1) * 99176230402757532787585873131798025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6138762060577143020047087123737507904575 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082P01LogArgument / pow2z q11EdgeS002G034082P01LogK)) = N3.frac (1123453608352) 1099511627776 := root129_rdn_cert (1123453608352 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P01LogDown = N3.frac (35107925261) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123453608352 : Int) * 34359738368 = (35107925261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082P01LogArgument / pow2z q11EdgeS002G034082P01LogK)) = q11EdgeS002G034082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P01LogUp_exact : rup (q11EdgeS002G034082P01LogArgument / pow2z q11EdgeS002G034082P01LogK) = q11EdgeS002G034082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G034082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P01LogArgument = N3.frac (101335803182173834947665890204686108374449) (24794057600689383196896468282949506250000) := rfl
  have hInt10 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101335803182173834947665890204686108374449 : Int) * 1 * (99176230402757532787585873131798025000000 : Int) = (101335803182173834947665890204686108374449 : Int) * 24794057600689383196896468282949506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P01LogArgument / pow2z q11EdgeS002G034082P01LogK) = N3.frac (101335803182173834947665890204686108374449) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99176230402757532787585873131798025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1123453608353 : Int)-1) * 99176230402757532787585873131798025000000 < (101335803182173834947665890204686108374449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93037468342180389767538786008060517095423 rfl
  have hInt18 : (101335803182173834947665890204686108374449 : Int) * 1099511627776 ≤ (1123453608353 : Int) * 99176230402757532787585873131798025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6138762060577143020047087123737507904576 rfl
  have hBridge19 : (rup (q11EdgeS002G034082P01LogArgument / pow2z q11EdgeS002G034082P01LogK)) = N3.frac (1123453608353) 1099511627776 := root129_rup_cert (1123453608353 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P01LogUp = N3.frac (1123453608353) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123453608353 : Int) * 1099511627776 = (1123453608353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082P01LogArgument / pow2z q11EdgeS002G034082P01LogK)) = q11EdgeS002G034082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P01LogY_exact : logCoordinate q11EdgeS002G034082P01LogDown = q11EdgeS002G034082P01LogY := by
  have hBridge1 : q11EdgeS002G034082P01LogDown = N3.frac (35107925261) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((35107925261 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (748186893 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082P01LogDown - (1 : Rat)) = N3.frac (748186893) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((35107925261 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (69467663629 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082P01LogDown + (1 : Rat)) = N3.frac (69467663629) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (748186893 : Int) * 34359738368 * (69467663629 : Int) = (748186893 : Int) * 34359738368 * (69467663629 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082P01LogDown - (1 : Rat)) / (q11EdgeS002G034082P01LogDown + (1 : Rat))) = N3.frac (748186893) (69467663629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082P01LogDown = ((q11EdgeS002G034082P01LogDown - (1 : Rat)) / (q11EdgeS002G034082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082P01LogDown = N3.frac (748186893) (69467663629) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt23 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (748186893 : Int) * 69467663629 = (748186893 : Int) * 69467663629 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082P01LogDown = q11EdgeS002G034082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082P01LogH0 : Rat := ((143948256825046730012944910792904343162738262632231610918486333606945013604837478584905841480051849366374138676 : Rat) / 143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055)
def q11EdgeS002G034082P01LogH1 : Rat := ((29830082832520107715745687872772438333307230392582452017970165725098113890239078972247287 : Rat) / 89484019939338834794648481004204022028204385949769543974758482471481155611784576378506565)
def q11EdgeS002G034082P01LogH2 : Rat := ((1236302727351145522727726745040371453342383598734508986983726257056 : Rat) / 6181001454178683663304451860989554009234148742009782126803854494655)
def q11EdgeS002G034082P01LogH3 : Rat := ((36598610782504816752477102151451582552134625 : Rat) / 256167161482852466303430116844246544625317691)
def q11EdgeS002G034082P01LogH4 : Rat := ((53088357243432496887092 : Rat) / 477749872717117055514459)
def q11EdgeS002G034082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P01LogP1 : Rat := ((559783626856993449 : Rat) / 4825756290071889449641)
def q11EdgeS002G034082P01LogP2 : Rat := ((313357708897169677413369919628915601 : Rat) / 23287923771168406027584556076749685875028881)
def q11EdgeS002G034082P01LogP3 : Rat := ((175412514790055606878229942673904235711386407030897849 : Rat) / 112381844621430612060080942927082800167893613491086947760070081721)
def q11EdgeS002G034082P01LogP4 : Rat := ((98193053725283332407619363212132650230460045672877897481947471181191201 : Rat) / 542327393571750513906960490934569830473965975453148751362172621039279730980512584112161)
def q11EdgeS002G034082P01LogP5 : Rat := ((54966863746502715472373338708917814097345938581401798705597980078260292059471977273442249 : Rat) / 2617139830807168226646358209598718644226392382142874271345537173362023437641268747506650598210587974905184201)
def q11EdgeS002G034082P01LogP6 : Rat := ((30769550344971477028799874188739064267206911036295712693359438513998458615571808695311298569231763072826801 : Rat) / 12629679000515372588897075916175463516140779228926300224184058965377494615259278092442814634594234166989697400519320701367618321841)
theorem q11EdgeS002G034082P01LogH6_exact : hsum (q11EdgeS002G034082P01LogY ^ 2) 6 0 = q11EdgeS002G034082P01LogH6 := by
  have hBridge1 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt2 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge6 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge8 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082P01LogH5_exact : hsum (q11EdgeS002G034082P01LogY ^ 2) 5 1 = q11EdgeS002G034082P01LogH5 := by
  have hBridge1 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt2 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge6 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge8 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559783626856993449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4825756290071889449641 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH6)) = q11EdgeS002G034082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P01LogY ^ 2) 5 0 q11EdgeS002G034082P01LogH6 q11EdgeS002G034082P01LogH5 q11EdgeS002G034082P01LogH6_exact hBridge32
theorem q11EdgeS002G034082P01LogH4_exact : hsum (q11EdgeS002G034082P01LogY ^ 2) 4 2 = q11EdgeS002G034082P01LogH4 := by
  have hBridge1 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt2 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge6 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge8 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P01LogH4 = N3.frac (53088357243432496887092) (477749872717117055514459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53083319190790783946051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559783626856993449 : Int) * (1 : Int) * (53083319190790783946051 : Int) = (559783626856993449 : Int) * 4825756290071889449641 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH5) = N3.frac (559783626856993449) (53083319190790783946051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53083319190790783946051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (477749872717117055514459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53083319190790783946051 + (559783626856993449 : Int) * 9) * (477749872717117055514459 : Int) = (53088357243432496887092 : Int) * 9 * 53083319190790783946051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH5)) = N3.frac (53088357243432496887092) (477749872717117055514459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (477749872717117055514459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (477749872717117055514459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53088357243432496887092 : Int) * 477749872717117055514459 = (53088357243432496887092 : Int) * 477749872717117055514459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH5)) = q11EdgeS002G034082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P01LogY ^ 2) 4 1 q11EdgeS002G034082P01LogH5 q11EdgeS002G034082P01LogH4 q11EdgeS002G034082P01LogH5_exact hBridge32
theorem q11EdgeS002G034082P01LogH3_exact : hsum (q11EdgeS002G034082P01LogY ^ 2) 3 3 = q11EdgeS002G034082P01LogH3 := by
  have hBridge1 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt2 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge6 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge8 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P01LogH3 = N3.frac (36598610782504816752477102151451582552134625) (256167161482852466303430116844246544625317691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P01LogH4 = N3.frac (53088357243432496887092) (477749872717117055514459) := rfl
  have hInt19 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (477749872717117055514459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (256167161482852466303430116844246544625317691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559783626856993449 : Int) * (53088357243432496887092 : Int) * (256167161482852466303430116844246544625317691 : Int) = (3301999240178709129942602273504748517812 : Int) * 4825756290071889449641 * 477749872717117055514459 := rfl
  have hBridge23 : ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH4) = N3.frac (3301999240178709129942602273504748517812) (256167161482852466303430116844246544625317691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256167161482852466303430116844246544625317691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (256167161482852466303430116844246544625317691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 256167161482852466303430116844246544625317691 + (3301999240178709129942602273504748517812 : Int) * 7) * (256167161482852466303430116844246544625317691 : Int) = (36598610782504816752477102151451582552134625 : Int) * 7 * 256167161482852466303430116844246544625317691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH4)) = N3.frac (36598610782504816752477102151451582552134625) (256167161482852466303430116844246544625317691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256167161482852466303430116844246544625317691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (256167161482852466303430116844246544625317691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36598610782504816752477102151451582552134625 : Int) * 256167161482852466303430116844246544625317691 = (36598610782504816752477102151451582552134625 : Int) * 256167161482852466303430116844246544625317691 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH4)) = q11EdgeS002G034082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P01LogY ^ 2) 3 2 q11EdgeS002G034082P01LogH4 q11EdgeS002G034082P01LogH3 q11EdgeS002G034082P01LogH4_exact hBridge32
theorem q11EdgeS002G034082P01LogH2_exact : hsum (q11EdgeS002G034082P01LogY ^ 2) 2 4 = q11EdgeS002G034082P01LogH2 := by
  have hBridge1 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt2 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge6 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge8 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P01LogH2 = N3.frac (1236302727351145522727726745040371453342383598734508986983726257056) (6181001454178683663304451860989554009234148742009782126803854494655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P01LogH3 = N3.frac (36598610782504816752477102151451582552134625) (256167161482852466303430116844246544625317691) := rfl
  have hInt19 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (256167161482852466303430116844246544625317691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1236200290835736732660890372197910801846829748401956425360770898931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559783626856993449 : Int) * (36598610782504816752477102151451582552134625 : Int) * (1236200290835736732660890372197910801846829748401956425360770898931 : Int) = (20487303081758013367274568492130299110770066510512324591071625 : Int) * 4825756290071889449641 * 256167161482852466303430116844246544625317691 := rfl
  have hBridge23 : ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH3) = N3.frac (20487303081758013367274568492130299110770066510512324591071625) (1236200290835736732660890372197910801846829748401956425360770898931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1236200290835736732660890372197910801846829748401956425360770898931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6181001454178683663304451860989554009234148742009782126803854494655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1236200290835736732660890372197910801846829748401956425360770898931 + (20487303081758013367274568492130299110770066510512324591071625 : Int) * 5) * (6181001454178683663304451860989554009234148742009782126803854494655 : Int) = (1236302727351145522727726745040371453342383598734508986983726257056 : Int) * 5 * 1236200290835736732660890372197910801846829748401956425360770898931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH3)) = N3.frac (1236302727351145522727726745040371453342383598734508986983726257056) (6181001454178683663304451860989554009234148742009782126803854494655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6181001454178683663304451860989554009234148742009782126803854494655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6181001454178683663304451860989554009234148742009782126803854494655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1236302727351145522727726745040371453342383598734508986983726257056 : Int) * 6181001454178683663304451860989554009234148742009782126803854494655 = (1236302727351145522727726745040371453342383598734508986983726257056 : Int) * 6181001454178683663304451860989554009234148742009782126803854494655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH3)) = q11EdgeS002G034082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P01LogY ^ 2) 2 3 q11EdgeS002G034082P01LogH3 q11EdgeS002G034082P01LogH2 q11EdgeS002G034082P01LogH3_exact hBridge32
theorem q11EdgeS002G034082P01LogH1_exact : hsum (q11EdgeS002G034082P01LogY ^ 2) 1 5 = q11EdgeS002G034082P01LogH1 := by
  have hBridge1 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt2 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge6 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge8 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P01LogH1 = N3.frac (29830082832520107715745687872772438333307230392582452017970165725098113890239078972247287) (89484019939338834794648481004204022028204385949769543974758482471481155611784576378506565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P01LogH2 = N3.frac (1236302727351145522727726745040371453342383598734508986983726257056) (6181001454178683663304451860989554009234148742009782126803854494655) := rfl
  have hInt19 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6181001454178683663304451860989554009234148742009782126803854494655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29828006646446278264882827001401340676068128649923181324919494157160385203928192126168855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559783626856993449 : Int) * (1236302727351145522727726745040371453342383598734508986983726257056 : Int) * (29828006646446278264882827001401340676068128649923181324919494157160385203928192126168855 : Int) = (692062024609816954286957123699219079700580886423564350223855979242895436962282026144 : Int) * 4825756290071889449641 * 6181001454178683663304451860989554009234148742009782126803854494655 := rfl
  have hBridge23 : ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH2) = N3.frac (692062024609816954286957123699219079700580886423564350223855979242895436962282026144) (29828006646446278264882827001401340676068128649923181324919494157160385203928192126168855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29828006646446278264882827001401340676068128649923181324919494157160385203928192126168855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89484019939338834794648481004204022028204385949769543974758482471481155611784576378506565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29828006646446278264882827001401340676068128649923181324919494157160385203928192126168855 + (692062024609816954286957123699219079700580886423564350223855979242895436962282026144 : Int) * 3) * (89484019939338834794648481004204022028204385949769543974758482471481155611784576378506565 : Int) = (29830082832520107715745687872772438333307230392582452017970165725098113890239078972247287 : Int) * 3 * 29828006646446278264882827001401340676068128649923181324919494157160385203928192126168855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH2)) = N3.frac (29830082832520107715745687872772438333307230392582452017970165725098113890239078972247287) (89484019939338834794648481004204022028204385949769543974758482471481155611784576378506565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89484019939338834794648481004204022028204385949769543974758482471481155611784576378506565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89484019939338834794648481004204022028204385949769543974758482471481155611784576378506565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29830082832520107715745687872772438333307230392582452017970165725098113890239078972247287 : Int) * 89484019939338834794648481004204022028204385949769543974758482471481155611784576378506565 = (29830082832520107715745687872772438333307230392582452017970165725098113890239078972247287 : Int) * 89484019939338834794648481004204022028204385949769543974758482471481155611784576378506565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH2)) = q11EdgeS002G034082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P01LogY ^ 2) 1 4 q11EdgeS002G034082P01LogH2 q11EdgeS002G034082P01LogH1 q11EdgeS002G034082P01LogH2_exact hBridge32
theorem q11EdgeS002G034082P01LogH0_exact : hsum (q11EdgeS002G034082P01LogY ^ 2) 0 6 = q11EdgeS002G034082P01LogH0 := by
  have hBridge1 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt2 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge6 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge8 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P01LogH0 = N3.frac (143948256825046730012944910792904343162738262632231610918486333606945013604837478584905841480051849366374138676) (143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P01LogH1 = N3.frac (29830082832520107715745687872772438333307230392582452017970165725098113890239078972247287) (89484019939338834794648481004204022028204385949769543974758482471481155611784576378506565) := rfl
  have hInt19 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89484019939338834794648481004204022028204385949769543974758482471481155611784576378506565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559783626856993449 : Int) * (29830082832520107715745687872772438333307230392582452017970165725098113890239078972247287 : Int) * (143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 : Int) = (5566130652477547395209264974817730286681614373525994481789072033724534567697472040058578469510746589007621 : Int) * 4825756290071889449641 * 89484019939338834794648481004204022028204385949769543974758482471481155611784576378506565 := rfl
  have hBridge23 : ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH1) = N3.frac (5566130652477547395209264974817730286681614373525994481789072033724534567697472040058578469510746589007621) (143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 + (5566130652477547395209264974817730286681614373525994481789072033724534567697472040058578469510746589007621 : Int) * 1) * (143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 : Int) = (143948256825046730012944910792904343162738262632231610918486333606945013604837478584905841480051849366374138676 : Int) * 1 * 143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH1)) = N3.frac (143948256825046730012944910792904343162738262632231610918486333606945013604837478584905841480051849366374138676) (143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143948256825046730012944910792904343162738262632231610918486333606945013604837478584905841480051849366374138676 : Int) * 143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 = (143948256825046730012944910792904343162738262632231610918486333606945013604837478584905841480051849366374138676 : Int) * 143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P01LogY ^ 2) * q11EdgeS002G034082P01LogH1)) = q11EdgeS002G034082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P01LogY ^ 2) 0 5 q11EdgeS002G034082P01LogH1 q11EdgeS002G034082P01LogH0 q11EdgeS002G034082P01LogH1_exact hBridge32
theorem q11EdgeS002G034082P01LogP0_exact : (q11EdgeS002G034082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P01LogP0 := by
  have hBridge1 : q11EdgeS002G034082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082P01LogP1_exact : (q11EdgeS002G034082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P01LogP1 := by
  have hBridge1 : q11EdgeS002G034082P01LogP1 = N3.frac (559783626856993449) (4825756290071889449641) := rfl
  have hBridge2 : q11EdgeS002G034082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt4 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge8 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge10 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (559783626856993449 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 1 * 4825756290071889449641 := rfl
  have hBridge15 : (q11EdgeS002G034082P01LogP0 * (q11EdgeS002G034082P01LogY ^ 2)) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (559783626856993449 : Int) * 4825756290071889449641 = (559783626856993449 : Int) * 4825756290071889449641 := rfl
  have hBridge19 : (q11EdgeS002G034082P01LogP0 * (q11EdgeS002G034082P01LogY ^ 2)) = q11EdgeS002G034082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P01LogY ^ 2) 0 q11EdgeS002G034082P01LogP0 q11EdgeS002G034082P01LogP1 q11EdgeS002G034082P01LogP0_exact hBridge19
theorem q11EdgeS002G034082P01LogP2_exact : (q11EdgeS002G034082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P01LogP2 := by
  have hBridge1 : q11EdgeS002G034082P01LogP2 = N3.frac (313357708897169677413369919628915601) (23287923771168406027584556076749685875028881) := rfl
  have hBridge2 : q11EdgeS002G034082P01LogP1 = N3.frac (559783626856993449) (4825756290071889449641) := rfl
  have hBridge3 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt4 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge8 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge10 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge9.trans hBridge8
  have hInt11 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23287923771168406027584556076749685875028881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (559783626856993449 : Int) * (559783626856993449 : Int) * (23287923771168406027584556076749685875028881 : Int) = (313357708897169677413369919628915601 : Int) * 4825756290071889449641 * 4825756290071889449641 := rfl
  have hBridge15 : (q11EdgeS002G034082P01LogP1 * (q11EdgeS002G034082P01LogY ^ 2)) = N3.frac (313357708897169677413369919628915601) (23287923771168406027584556076749685875028881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23287923771168406027584556076749685875028881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23287923771168406027584556076749685875028881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (313357708897169677413369919628915601 : Int) * 23287923771168406027584556076749685875028881 = (313357708897169677413369919628915601 : Int) * 23287923771168406027584556076749685875028881 := rfl
  have hBridge19 : (q11EdgeS002G034082P01LogP1 * (q11EdgeS002G034082P01LogY ^ 2)) = q11EdgeS002G034082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P01LogY ^ 2) 1 q11EdgeS002G034082P01LogP1 q11EdgeS002G034082P01LogP2 q11EdgeS002G034082P01LogP1_exact hBridge19
theorem q11EdgeS002G034082P01LogP3_exact : (q11EdgeS002G034082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P01LogP3 := by
  have hBridge1 : q11EdgeS002G034082P01LogP3 = N3.frac (175412514790055606878229942673904235711386407030897849) (112381844621430612060080942927082800167893613491086947760070081721) := rfl
  have hBridge2 : q11EdgeS002G034082P01LogP2 = N3.frac (313357708897169677413369919628915601) (23287923771168406027584556076749685875028881) := rfl
  have hBridge3 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt4 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge8 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge10 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge9.trans hBridge8
  have hInt11 : (23287923771168406027584556076749685875028881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112381844621430612060080942927082800167893613491086947760070081721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (313357708897169677413369919628915601 : Int) * (559783626856993449 : Int) * (112381844621430612060080942927082800167893613491086947760070081721 : Int) = (175412514790055606878229942673904235711386407030897849 : Int) * 23287923771168406027584556076749685875028881 * 4825756290071889449641 := rfl
  have hBridge15 : (q11EdgeS002G034082P01LogP2 * (q11EdgeS002G034082P01LogY ^ 2)) = N3.frac (175412514790055606878229942673904235711386407030897849) (112381844621430612060080942927082800167893613491086947760070081721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (112381844621430612060080942927082800167893613491086947760070081721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (112381844621430612060080942927082800167893613491086947760070081721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175412514790055606878229942673904235711386407030897849 : Int) * 112381844621430612060080942927082800167893613491086947760070081721 = (175412514790055606878229942673904235711386407030897849 : Int) * 112381844621430612060080942927082800167893613491086947760070081721 := rfl
  have hBridge19 : (q11EdgeS002G034082P01LogP2 * (q11EdgeS002G034082P01LogY ^ 2)) = q11EdgeS002G034082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P01LogY ^ 2) 2 q11EdgeS002G034082P01LogP2 q11EdgeS002G034082P01LogP3 q11EdgeS002G034082P01LogP2_exact hBridge19
theorem q11EdgeS002G034082P01LogP4_exact : (q11EdgeS002G034082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P01LogP4 := by
  have hBridge1 : q11EdgeS002G034082P01LogP4 = N3.frac (98193053725283332407619363212132650230460045672877897481947471181191201) (542327393571750513906960490934569830473965975453148751362172621039279730980512584112161) := rfl
  have hBridge2 : q11EdgeS002G034082P01LogP3 = N3.frac (175412514790055606878229942673904235711386407030897849) (112381844621430612060080942927082800167893613491086947760070081721) := rfl
  have hBridge3 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt4 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge8 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge10 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge9.trans hBridge8
  have hInt11 : (112381844621430612060080942927082800167893613491086947760070081721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (542327393571750513906960490934569830473965975453148751362172621039279730980512584112161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175412514790055606878229942673904235711386407030897849 : Int) * (559783626856993449 : Int) * (542327393571750513906960490934569830473965975453148751362172621039279730980512584112161 : Int) = (98193053725283332407619363212132650230460045672877897481947471181191201 : Int) * 112381844621430612060080942927082800167893613491086947760070081721 * 4825756290071889449641 := rfl
  have hBridge15 : (q11EdgeS002G034082P01LogP3 * (q11EdgeS002G034082P01LogY ^ 2)) = N3.frac (98193053725283332407619363212132650230460045672877897481947471181191201) (542327393571750513906960490934569830473965975453148751362172621039279730980512584112161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (542327393571750513906960490934569830473965975453148751362172621039279730980512584112161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (542327393571750513906960490934569830473965975453148751362172621039279730980512584112161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98193053725283332407619363212132650230460045672877897481947471181191201 : Int) * 542327393571750513906960490934569830473965975453148751362172621039279730980512584112161 = (98193053725283332407619363212132650230460045672877897481947471181191201 : Int) * 542327393571750513906960490934569830473965975453148751362172621039279730980512584112161 := rfl
  have hBridge19 : (q11EdgeS002G034082P01LogP3 * (q11EdgeS002G034082P01LogY ^ 2)) = q11EdgeS002G034082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P01LogY ^ 2) 3 q11EdgeS002G034082P01LogP3 q11EdgeS002G034082P01LogP4 q11EdgeS002G034082P01LogP3_exact hBridge19
theorem q11EdgeS002G034082P01LogP5_exact : (q11EdgeS002G034082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P01LogP5 := by
  have hBridge1 : q11EdgeS002G034082P01LogP5 = N3.frac (54966863746502715472373338708917814097345938581401798705597980078260292059471977273442249) (2617139830807168226646358209598718644226392382142874271345537173362023437641268747506650598210587974905184201) := rfl
  have hBridge2 : q11EdgeS002G034082P01LogP4 = N3.frac (98193053725283332407619363212132650230460045672877897481947471181191201) (542327393571750513906960490934569830473965975453148751362172621039279730980512584112161) := rfl
  have hBridge3 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt4 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge8 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge10 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge9.trans hBridge8
  have hInt11 : (542327393571750513906960490934569830473965975453148751362172621039279730980512584112161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2617139830807168226646358209598718644226392382142874271345537173362023437641268747506650598210587974905184201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98193053725283332407619363212132650230460045672877897481947471181191201 : Int) * (559783626856993449 : Int) * (2617139830807168226646358209598718644226392382142874271345537173362023437641268747506650598210587974905184201 : Int) = (54966863746502715472373338708917814097345938581401798705597980078260292059471977273442249 : Int) * 542327393571750513906960490934569830473965975453148751362172621039279730980512584112161 * 4825756290071889449641 := rfl
  have hBridge15 : (q11EdgeS002G034082P01LogP4 * (q11EdgeS002G034082P01LogY ^ 2)) = N3.frac (54966863746502715472373338708917814097345938581401798705597980078260292059471977273442249) (2617139830807168226646358209598718644226392382142874271345537173362023437641268747506650598210587974905184201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2617139830807168226646358209598718644226392382142874271345537173362023437641268747506650598210587974905184201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2617139830807168226646358209598718644226392382142874271345537173362023437641268747506650598210587974905184201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54966863746502715472373338708917814097345938581401798705597980078260292059471977273442249 : Int) * 2617139830807168226646358209598718644226392382142874271345537173362023437641268747506650598210587974905184201 = (54966863746502715472373338708917814097345938581401798705597980078260292059471977273442249 : Int) * 2617139830807168226646358209598718644226392382142874271345537173362023437641268747506650598210587974905184201 := rfl
  have hBridge19 : (q11EdgeS002G034082P01LogP4 * (q11EdgeS002G034082P01LogY ^ 2)) = q11EdgeS002G034082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P01LogY ^ 2) 4 q11EdgeS002G034082P01LogP4 q11EdgeS002G034082P01LogP5 q11EdgeS002G034082P01LogP4_exact hBridge19
theorem q11EdgeS002G034082P01LogP6_exact : (q11EdgeS002G034082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P01LogP6 := by
  have hBridge1 : q11EdgeS002G034082P01LogP6 = N3.frac (30769550344971477028799874188739064267206911036295712693359438513998458615571808695311298569231763072826801) (12629679000515372588897075916175463516140779228926300224184058965377494615259278092442814634594234166989697400519320701367618321841) := rfl
  have hBridge2 : q11EdgeS002G034082P01LogP5 = N3.frac (54966863746502715472373338708917814097345938581401798705597980078260292059471977273442249) (2617139830807168226646358209598718644226392382142874271345537173362023437641268747506650598210587974905184201) := rfl
  have hBridge3 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hInt4 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge8 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge10 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge9.trans hBridge8
  have hInt11 : (2617139830807168226646358209598718644226392382142874271345537173362023437641268747506650598210587974905184201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12629679000515372588897075916175463516140779228926300224184058965377494615259278092442814634594234166989697400519320701367618321841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54966863746502715472373338708917814097345938581401798705597980078260292059471977273442249 : Int) * (559783626856993449 : Int) * (12629679000515372588897075916175463516140779228926300224184058965377494615259278092442814634594234166989697400519320701367618321841 : Int) = (30769550344971477028799874188739064267206911036295712693359438513998458615571808695311298569231763072826801 : Int) * 2617139830807168226646358209598718644226392382142874271345537173362023437641268747506650598210587974905184201 * 4825756290071889449641 := rfl
  have hBridge15 : (q11EdgeS002G034082P01LogP5 * (q11EdgeS002G034082P01LogY ^ 2)) = N3.frac (30769550344971477028799874188739064267206911036295712693359438513998458615571808695311298569231763072826801) (12629679000515372588897075916175463516140779228926300224184058965377494615259278092442814634594234166989697400519320701367618321841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12629679000515372588897075916175463516140779228926300224184058965377494615259278092442814634594234166989697400519320701367618321841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12629679000515372588897075916175463516140779228926300224184058965377494615259278092442814634594234166989697400519320701367618321841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30769550344971477028799874188739064267206911036295712693359438513998458615571808695311298569231763072826801 : Int) * 12629679000515372588897075916175463516140779228926300224184058965377494615259278092442814634594234166989697400519320701367618321841 = (30769550344971477028799874188739064267206911036295712693359438513998458615571808695311298569231763072826801 : Int) * 12629679000515372588897075916175463516140779228926300224184058965377494615259278092442814634594234166989697400519320701367618321841 := rfl
  have hBridge19 : (q11EdgeS002G034082P01LogP5 * (q11EdgeS002G034082P01LogY ^ 2)) = q11EdgeS002G034082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P01LogY ^ 2) 5 q11EdgeS002G034082P01LogP5 q11EdgeS002G034082P01LogP6 q11EdgeS002G034082P01LogP5_exact hBridge19
def q11EdgeS002G034082P01LogPositive : QI := ⟨((1547931803913 : Rat) / 1099511627776), ((1547931803915 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G034082P01LogPositive_exact : logPos q11EdgeS002G034082P01LogArgument q11EdgeS002G034082P01LogK = q11EdgeS002G034082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082P01LogArgument q11EdgeS002G034082P01LogK q11EdgeS002G034082P01LogDown q11EdgeS002G034082P01LogUp q11EdgeS002G034082P01LogY q11EdgeS002G034082P01LogH0 q11EdgeS002G034082P01LogP6 q11EdgeS002G034082P01LogPositive
    q11EdgeS002G034082P01LogDown_exact q11EdgeS002G034082P01LogUp_exact q11EdgeS002G034082P01LogY_exact q11EdgeS002G034082P01LogH0_exact q11EdgeS002G034082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P01LogDown = N3.frac (35107925261) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G034082P01LogUp = N3.frac (1123453608353) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082P01LogY = N3.frac (748186893) (69467663629) := rfl
  have hBridge7 : q11EdgeS002G034082P01LogH0 = N3.frac (143948256825046730012944910792904343162738262632231610918486333606945013604837478584905841480051849366374138676) (143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055) := rfl
  have hBridge8 : q11EdgeS002G034082P01LogP6 = N3.frac (30769550344971477028799874188739064267206911036295712693359438513998458615571808695311298569231763072826801) (12629679000515372588897075916175463516140779228926300224184058965377494615259278092442814634594234166989697400519320701367618321841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (35107925261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35107925260 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (69467663629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69467663628 rfl
  have hInt15 : (0 : Int) * 69467663629 ≤ (748186893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748186893 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G034082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (748186893 : Int) * (143948256825046730012944910792904343162738262632231610918486333606945013604837478584905841480051849366374138676 : Int) * (9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595 : Int) = (107700199026697757508195102586305266957134934091027370629487166204341672950846082872394738234510514656331485491547573668 : Int) * 69467663629 * 143942690694394252465549701527929525432451581017858084924004544534911289070269781112865782901582338619785131055 := rfl
  have hBridge21 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogH0) = N3.frac (107700199026697757508195102586305266957134934091027370629487166204341672950846082872394738234510514656331485491547573668) (9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (107700199026697757508195102586305266957134934091027370629487166204341672950846082872394738234510514656331485491547573668 : Int) * (9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595 : Int) = (215400398053395515016390205172610533914269868182054741258974332408683345901692165744789476469021029312662970983095147336 : Int) * 1 * 9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogH0)) = N3.frac (215400398053395515016390205172610533914269868182054741258974332408683345901692165744789476469021029312662970983095147336) (9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12629679000515372588897075916175463516140779228926300224184058965377494615259278092442814634594234166989697400519320701367618321841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (877354292550046820649108969846554099682429263685002210805085499190745552939590301147186213953990806015299314527771860398182069854508052020989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (748186893 : Int) * (30769550344971477028799874188739064267206911036295712693359438513998458615571808695311298569231763072826801 : Int) * (877354292550046820649108969846554099682429263685002210805085499190745552939590301147186213953990806015299314527771860398182069854508052020989 : Int) = (23021374271611287571798649388063576081808860556373499509265260034013043758373752966135344144308858210370416967319293 : Int) * 69467663629 * 12629679000515372588897075916175463516140779228926300224184058965377494615259278092442814634594234166989697400519320701367618321841 := rfl
  have hBridge31 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogP6) = N3.frac (23021374271611287571798649388063576081808860556373499509265260034013043758373752966135344144308858210370416967319293) (877354292550046820649108969846554099682429263685002210805085499190745552939590301147186213953990806015299314527771860398182069854508052020989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (69467663629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (748186893 : Int) * (748186893 : Int) * (4825756290071889449641 : Int) = (559783626856993449 : Int) * 69467663629 * 69467663629 := rfl
  have hBridge36 : (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) = N3.frac (559783626856993449) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G034082P01LogY ^ 2) = (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogY) := pow_two q11EdgeS002G034082P01LogY
  have hBridge38 : (q11EdgeS002G034082P01LogY ^ 2) = N3.frac (559783626856993449) (4825756290071889449641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4825756290071889449641 - (559783626856993449 : Int) * 1) * (4825756290071889449641 : Int) = (4825196506445032456192 : Int) * 1 * 4825756290071889449641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G034082P01LogY ^ 2)) = N3.frac (4825196506445032456192) (4825756290071889449641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (877354292550046820649108969846554099682429263685002210805085499190745552939590301147186213953990806015299314527771860398182069854508052020989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4825756290071889449641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (877252520198025516954445046425292251486369875233000454740856033005671275115009347665900680582774744759650673519554951932734334973667723706368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4825196506445032456192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (23021374271611287571798649388063576081808860556373499509265260034013043758373752966135344144308858210370416967319293 : Int) * 4825756290071889449641 * (877252520198025516954445046425292251486369875233000454740856033005671275115009347665900680582774744759650673519554951932734334973667723706368 : Int) = (23021374271611287571798649388063576081808860556373499509265260034013043758373752966135344144308858210370416967319293 : Int) * 877354292550046820649108969846554099682429263685002210805085499190745552939590301147186213953990806015299314527771860398182069854508052020989 * (4825196506445032456192 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogP6) / ((1 : Rat) - (q11EdgeS002G034082P01LogY ^ 2))) = N3.frac (23021374271611287571798649388063576081808860556373499509265260034013043758373752966135344144308858210370416967319293) (877252520198025516954445046425292251486369875233000454740856033005671275115009347665900680582774744759650673519554951932734334973667723706368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (877252520198025516954445046425292251486369875233000454740856033005671275115009347665900680582774744759650673519554951932734334973667723706368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (438626260099012758477222523212646125743184937616500227370428016502835637557504673832950340291387372379825336759777475966367167486833861853184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (23021374271611287571798649388063576081808860556373499509265260034013043758373752966135344144308858210370416967319293 : Int) * (438626260099012758477222523212646125743184937616500227370428016502835637557504673832950340291387372379825336759777475966367167486833861853184 : Int) = (23021374271611287571798649388063576081808860556373499509265260034013043758373752966135344144308858210370416967319293 : Int) * 1 * 877252520198025516954445046425292251486369875233000454740856033005671275115009347665900680582774744759650673519554951932734334973667723706368 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogP6) / ((1 : Rat) - (q11EdgeS002G034082P01LogY ^ 2)))) = N3.frac (23021374271611287571798649388063576081808860556373499509265260034013043758373752966135344144308858210370416967319293) (438626260099012758477222523212646125743184937616500227370428016502835637557504673832950340291387372379825336759777475966367167486833861853184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G034082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G034082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G034082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G034082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1123453608353 : Int) * 34359738368 - (35107925261 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS002G034082P01LogUp - q11EdgeS002G034082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1123453608352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (35107925261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1123453608352 : Int) = (1 : Int) * 1099511627776 * (35107925261 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G034082P01LogUp - q11EdgeS002G034082P01LogDown) / q11EdgeS002G034082P01LogDown) = N3.frac (1) (1123453608352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (438626260099012758477222523212646125743184937616500227370428016502835637557504673832950340291387372379825336759777475966367167486833861853184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((215400398053395515016390205172610533914269868182054741258974332408683345901692165744789476469021029312662970983095147336 : Int) * 438626260099012758477222523212646125743184937616500227370428016502835637557504673832950340291387372379825336759777475966367167486833861853184 - (23021374271611287571798649388063576081808860556373499509265260034013043758373752966135344144308858210370416967319293 : Int) * 9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595) * (24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120 : Int) = (519674624087056704351795559996857275022877131437089228912781941113640316567404127718061064809781846253060445164034323760857062799754900191141 : Int) * 9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595 * 438626260099012758477222523212646125743184937616500227370428016502835637557504673832950340291387372379825336759777475966367167486833861853184 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogP6) / ((1 : Rat) - (q11EdgeS002G034082P01LogY ^ 2))))) = N3.frac (519674624087056704351795559996857275022877131437089228912781941113640316567404127718061064809781846253060445164034323760857062799754900191141) (24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G034082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2300686293167658015846942784947923366153256565943480730569223490491481787267947870331980582811956928338088371447349660697001858880602112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((519674624087056704351795559996857275022877131437089228912781941113640316567404127718061064809781846253060445164034323760857062799754900191141 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120) * (2300686293167658015846942784947923366153256565943480730569223490491481787267947870331980582811956928338088371447349660697001858880602112000000000000000000000 : Int) = (3238988469112137712676965451516788067288374702050329481481680702932429032648616892764639137632479222215528356649018623781023698739557308896917666789928080533 : Int) * 24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogP6) / ((1 : Rat) - (q11EdgeS002G034082P01LogY ^ 2))))) + ((q11EdgeS002G034082P01LogK : Rat) * L2.lo)) = N3.frac (3238988469112137712676965451516788067288374702050329481481680702932429032648616892764639137632479222215528356649018623781023698739557308896917666789928080533) (2300686293167658015846942784947923366153256565943480730569223490491481787267947870331980582811956928338088371447349660697001858880602112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (438626260099012758477222523212646125743184937616500227370428016502835637557504673832950340291387372379825336759777475966367167486833861853184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((215400398053395515016390205172610533914269868182054741258974332408683345901692165744789476469021029312662970983095147336 : Int) * 438626260099012758477222523212646125743184937616500227370428016502835637557504673832950340291387372379825336759777475966367167486833861853184 + (23021374271611287571798649388063576081808860556373499509265260034013043758373752966135344144308858210370416967319293 : Int) * 9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595) * (24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120 : Int) = (519674624087056704351798092348027152264510029288521915906150940088301517652350146896664806244595267365886720051890197735260203545621305313371 : Int) * 9999362419011368366187710576323555621559147190977806885558863727418567676488285298632017490830861511086409608384421898595 * 438626260099012758477222523212646125743184937616500227370428016502835637557504673832950340291387372379825336759777475966367167486833861853184 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogP6) / ((1 : Rat) - (q11EdgeS002G034082P01LogY ^ 2))))) = N3.frac (519674624087056704351798092348027152264510029288521915906150940088301517652350146896664806244595267365886720051890197735260203545621305313371) (24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1123453608352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((519674624087056704351798092348027152264510029288521915906150940088301517652350146896664806244595267365886720051890197735260203545621305313371 : Int) * 1123453608352 + (1 : Int) * 24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120) * (24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120 : Int) = (519674624108530171637050730240519736825721520943038660763600913505940984848441850233504752986966321696695985080700833084295833270787181987931 : Int) * 24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120 * 1123453608352 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogP6) / ((1 : Rat) - (q11EdgeS002G034082P01LogY ^ 2))))) + ((q11EdgeS002G034082P01LogUp - q11EdgeS002G034082P01LogDown) / q11EdgeS002G034082P01LogDown)) = N3.frac (519674624108530171637050730240519736825721520943038660763600913505940984848441850233504752986966321696695985080700833084295833270787181987931) (24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G034082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2300686293167658015846942784947923366153256565943480730569223490491481787267947870331980582811956928338088371447349660697001858880602112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((519674624108530171637050730240519736825721520943038660763600913505940984848441850233504752986966321696695985080700833084295833270787181987931 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120) * (2300686293167658015846942784947923366153256565943480730569223490491481787267947870331980582811956928338088371447349660697001858880602112000000000000000000000 : Int) = (3238988469114185582104980593848345709770687750132618271772758251486860537212118708973550614560094386930843229137871994474728261643400979184344652380247878507 : Int) * 24124444305445701716247238776695536915875171568907512505373540907655960065662757060812268716026305480890393521787761178150194211775862401925120 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogP6) / ((1 : Rat) - (q11EdgeS002G034082P01LogY ^ 2))))) + ((q11EdgeS002G034082P01LogUp - q11EdgeS002G034082P01LogDown) / q11EdgeS002G034082P01LogDown)) + ((q11EdgeS002G034082P01LogK : Rat) * L2.hi)) = N3.frac (3238988469114185582104980593848345709770687750132618271772758251486860537212118708973550614560094386930843229137871994474728261643400979184344652380247878507) (2300686293167658015846942784947923366153256565943480730569223490491481787267947870331980582811956928338088371447349660697001858880602112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2300686293167658015846942784947923366153256565943480730569223490491481787267947870331980582811956928338088371447349660697001858880602112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1547931803913 : Int) * 2300686293167658015846942784947923366153256565943480730569223490491481787267947870331980582811956928338088371447349660697001858880602112000000000000000000000 ≤ (3238988469112137712676965451516788067288374702050329481481680702932429032648616892764639137632479222215528356649018623781023698739557308896917666789928080533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254794525095188446799416122560243312373004788871557049389136299021945590030297345322558316658402562544376760834146452998210075130326545245800468810047684608 rfl
  have hInt114 : (3238988469112137712676965451516788067288374702050329481481680702932429032648616892764639137632479222215528356649018623781023698739557308896917666789928080533 : Int) * 1099511627776 < ((1547931803913 : Int)+1) * 2300686293167658015846942784947923366153256565943480730569223490491481787267947870331980582811956928338088371447349660697001858880602112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2045891768072469569047526662387680053780251777071923681180087191469536197237650525009422266153554365793711610613203207698791783750275566754199531189952315391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogP6) / ((1 : Rat) - (q11EdgeS002G034082P01LogY ^ 2))))) + ((q11EdgeS002G034082P01LogK : Rat) * L2.lo))) = N3.frac (1547931803913) 1099511627776 := root129_rdn_cert (1547931803913 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2300686293167658015846942784947923366153256565943480730569223490491481787267947870331980582811956928338088371447349660697001858880602112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1547931803915 : Int)-1) * 2300686293167658015846942784947923366153256565943480730569223490491481787267947870331980582811956928338088371447349660697001858880602112000000000000000000000 < (3238988469114185582104980593848345709770687750132618271772758251486860537212118708973550614560094386930843229137871994474728261643400979184344652380247878507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205764480197165632699740716913388732781251231588656578950572129443118101354988748760994815684660720807338416606235066344947501012815146407217807602254610431 rfl
  have hInt118 : (3238988469114185582104980593848345709770687750132618271772758251486860537212118708973550614560094386930843229137871994474728261643400979184344652380247878507 : Int) * 1099511627776 ≤ (1547931803915 : Int) * 2300686293167658015846942784947923366153256565943480730569223490491481787267947870331980582811956928338088371447349660697001858880602112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2094921812970492383147202068034534633372005334354824151618651361048363685912959121570985767127296207530749954841114594352054357867786965592782192397745389568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogP6) / ((1 : Rat) - (q11EdgeS002G034082P01LogY ^ 2))))) + ((q11EdgeS002G034082P01LogUp - q11EdgeS002G034082P01LogDown) / q11EdgeS002G034082P01LogDown)) + ((q11EdgeS002G034082P01LogK : Rat) * L2.hi))) = N3.frac (1547931803915) 1099511627776 := root129_rup_cert (1547931803915 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G034082P01LogPositive.lo = N3.frac (1547931803913) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G034082P01LogPositive.hi = N3.frac (1547931803915) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1547931803913 : Int) * 1099511627776 = (1547931803913 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogP6) / ((1 : Rat) - (q11EdgeS002G034082P01LogY ^ 2))))) + ((q11EdgeS002G034082P01LogK : Rat) * L2.lo))) = q11EdgeS002G034082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1547931803915 : Int) * 1099511627776 = (1547931803915 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P01LogY * q11EdgeS002G034082P01LogP6) / ((1 : Rat) - (q11EdgeS002G034082P01LogY ^ 2))))) + ((q11EdgeS002G034082P01LogUp - q11EdgeS002G034082P01LogDown) / q11EdgeS002G034082P01LogDown)) + ((q11EdgeS002G034082P01LogK : Rat) * L2.hi))) = q11EdgeS002G034082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G034082P01LogValue : QI := ⟨((1547931803913 : Rat) / 1099511627776), ((1547931803915 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G034082P01LogValue_exact : logI q11EdgeS002G034082P01LogArgument = q11EdgeS002G034082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082P01LogArgument q11EdgeS002G034082P01LogK q11EdgeS002G034082P01LogPositive q11EdgeS002G034082P01LogValue q11EdgeS002G034082P01LogK_exact q11EdgeS002G034082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P01LogArgument = N3.frac (101335803182173834947665890204686108374449) (24794057600689383196896468282949506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24794057600689383196896468282949506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24794057600689383196896468282949506249999 rfl
  have hInt7 : (0 : Int) * 24794057600689383196896468282949506250000 < (101335803182173834947665890204686108374449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101335803182173834947665890204686108374448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P01LogPositive.lo = N3.frac (1547931803913) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G034082P01LogPositive.hi = N3.frac (1547931803915) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G034082P01LogValue.lo = N3.frac (1547931803913) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G034082P01LogValue.hi = N3.frac (1547931803915) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1547931803913 : Int) * 1099511627776 = (1547931803913 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G034082P01LogPositive.lo = q11EdgeS002G034082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1547931803915 : Int) * 1099511627776 = (1547931803915 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G034082P01LogPositive.hi = q11EdgeS002G034082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082P01AtanMagnitude : Rat := ((45252868700745248449 : Rat) / 4500609993750000000)
def q11EdgeS002G034082P01AtanReduced : Rat := ((4500609993750000000 : Rat) / 45252868700745248449)
def q11EdgeS002G034082P01AtanRatio : Rat := ((4500609993750000000 : Rat) / 45252868700745248449)
def q11EdgeS002G034082P01AtanDown : Rat := ((109351587253 : Rat) / 1099511627776)
def q11EdgeS002G034082P01AtanUp : Rat := ((54675793627 : Rat) / 549755813888)
def q11EdgeS002G034082P01AtanIndex : Nat := 0
theorem q11EdgeS002G034082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082P01AtanArgument = q11EdgeS002G034082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082P01AtanArgument = N3.frac (45252868700745248449) (4500609993750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4500609993750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4500609993749999999 rfl
  have hInt5 : (0 : Int) * 4500609993750000000 ≤ (45252868700745248449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45252868700745248449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082P01AtanMagnitude = N3.frac (45252868700745248449) (4500609993750000000) := rfl
  have hInt8 : (4500609993750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4500609993750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45252868700745248449 : Int) * 4500609993750000000 = (45252868700745248449 : Int) * 4500609993750000000 := rfl
  have hBridge11 : q11EdgeS002G034082P01AtanArgument = q11EdgeS002G034082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082P01AtanMagnitude = q11EdgeS002G034082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G034082P01AtanMagnitude = N3.frac (45252868700745248449) (4500609993750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4500609993750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4500609993749999999 rfl
  have hInt5 : (1 : Int) * 4500609993750000000 < (45252868700745248449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40752258706995248448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4500609993750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45252868700745248449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45252868700745248449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4500609993750000000 * (45252868700745248449 : Int) = (4500609993750000000 : Int) * 1 * (45252868700745248449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082P01AtanMagnitude) = N3.frac (4500609993750000000) (45252868700745248449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082P01AtanReduced = N3.frac (4500609993750000000) (45252868700745248449) := rfl
  have hInt14 : (45252868700745248449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (45252868700745248449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4500609993750000000 : Int) * 45252868700745248449 = (4500609993750000000 : Int) * 45252868700745248449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082P01AtanMagnitude) = q11EdgeS002G034082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082P01AtanIndex_exact : atIdx q11EdgeS002G034082P01AtanReduced = q11EdgeS002G034082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G034082P01AtanReduced = N3.frac (4500609993750000000) (45252868700745248449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (45252868700745248449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45252868700745248448 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4500609993750000000 : Int) * 8 < (1 : Int) * 45252868700745248449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9247988750745248448 rfl
  have hBridge13 : q11EdgeS002G034082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G034082P01AtanIndex]
theorem q11EdgeS002G034082P01AtanRatio_exact : (q11EdgeS002G034082P01AtanReduced - (q11EdgeS002G034082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082P01AtanReduced * ((q11EdgeS002G034082P01AtanIndex : Rat) / 4)) = q11EdgeS002G034082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G034082P01AtanReduced = N3.frac (4500609993750000000) (45252868700745248449) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G034082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G034082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G034082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (45252868700745248449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45252868700745248449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4500609993750000000 : Int) * 1 - (0 : Int) * 45252868700745248449) * (45252868700745248449 : Int) = (4500609993750000000 : Int) * 45252868700745248449 * 1 := rfl
  have hBridge16 : (q11EdgeS002G034082P01AtanReduced - ((q11EdgeS002G034082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4500609993750000000) (45252868700745248449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (45252868700745248449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4500609993750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 45252868700745248449 * 1 := rfl
  have hBridge22 : (q11EdgeS002G034082P01AtanReduced * ((q11EdgeS002G034082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082P01AtanReduced * ((q11EdgeS002G034082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (45252868700745248449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45252868700745248449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4500609993750000000 : Int) * 1 * (45252868700745248449 : Int) = (4500609993750000000 : Int) * 45252868700745248449 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P01AtanReduced - ((q11EdgeS002G034082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P01AtanReduced * ((q11EdgeS002G034082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4500609993750000000) (45252868700745248449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082P01AtanRatio = N3.frac (4500609993750000000) (45252868700745248449) := rfl
  have hInt35 : (45252868700745248449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (45252868700745248449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4500609993750000000 : Int) * 45252868700745248449 = (4500609993750000000 : Int) * 45252868700745248449 := rfl
  have hBridge38 : ((q11EdgeS002G034082P01AtanReduced - ((q11EdgeS002G034082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P01AtanReduced * ((q11EdgeS002G034082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082P01AtanDown_exact : rdn q11EdgeS002G034082P01AtanRatio = q11EdgeS002G034082P01AtanDown := by
  have hBridge1 : q11EdgeS002G034082P01AtanRatio = N3.frac (4500609993750000000) (45252868700745248449) := rfl
  have hInt2 : 0 < (45252868700745248449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (109351587253 : Int) * 45252868700745248449 ≤ (4500609993750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34898904504013579403 rfl
  have hInt4 : (4500609993750000000 : Int) * 1099511627776 < ((109351587253 : Int)+1) * 45252868700745248449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10353964196731669045 rfl
  have hBridge5 : (rdn q11EdgeS002G034082P01AtanRatio) = N3.frac (109351587253) 1099511627776 := root129_rdn_cert (109351587253 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109351587253 : Int) * 1099511627776 = (109351587253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082P01AtanRatio) = q11EdgeS002G034082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082P01AtanUp_exact : rup q11EdgeS002G034082P01AtanRatio = q11EdgeS002G034082P01AtanUp := by
  have hBridge1 : q11EdgeS002G034082P01AtanRatio = N3.frac (4500609993750000000) (45252868700745248449) := rfl
  have hInt2 : 0 < (45252868700745248449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((109351587254 : Int)-1) * 45252868700745248449 < (4500609993750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34898904504013579402 rfl
  have hInt4 : (4500609993750000000 : Int) * 1099511627776 ≤ (109351587254 : Int) * 45252868700745248449 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10353964196731669046 rfl
  have hBridge5 : (rup q11EdgeS002G034082P01AtanRatio) = N3.frac (109351587254) 1099511627776 := root129_rup_cert (109351587254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P01AtanUp = N3.frac (54675793627) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109351587254 : Int) * 549755813888 = (54675793627 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082P01AtanRatio) = q11EdgeS002G034082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082P01AtanH0 : Rat := ((8918169083187246326205157154492464149696060449065086063914550758011105814495362339624476721353164599751927748760656845838973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G034082P01AtanH1 : Rat := ((2452526288737449048661115231140430846029780753604910079821421945952311742536868838276778435875676763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G034082P01AtanH2 : Rat := ((1215840260791700942410441915803492791649676643899990841729670897102279705613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G034082P01AtanH3 : Rat := ((143584554008654637575292117671278313773847702431759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G034082P01AtanH4 : Rat := ((13190564089048166672993855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G034082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P01AtanP1 : Rat := ((11957769634750472086009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G034082P01AtanP2 : Rat := ((142988254637760438599049321253290699893548081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G034082P01AtanP3 : Rat := ((1709820609433380136179019619966353659446908925305562976588408898729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G034082P01AtanP4 : Rat := ((20445640964353019577842914053838017235495712639380987663084635060369439851625411058782561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G034082P01AtanP5 : Rat := ((244484264686550896788446569906717871919882378863690929698214348870867264836627757073122074621109319873621289049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G034082P01AtanP6 : Rat := ((2923486516443135457928046861702184337537206196710282238894291708030810257947598794501404148919079908266391037397256747111474577815441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G034082P01AtanH6_exact : hsum (-q11EdgeS002G034082P01AtanDown ^ 2) 6 0 = q11EdgeS002G034082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge8 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (-11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082P01AtanH5_exact : hsum (-q11EdgeS002G034082P01AtanDown ^ 2) 5 1 = q11EdgeS002G034082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge8 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (-11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11957769634750472086009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH6)) = q11EdgeS002G034082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P01AtanDown ^ 2) 5 0 q11EdgeS002G034082P01AtanH6 q11EdgeS002G034082P01AtanH5 q11EdgeS002G034082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_24705d45a48005c2 : q11EdgeS002G034082P01AtanH4 = N3.frac (13190564089048166672993855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanH4_exact : hsum (-q11EdgeS002G034082P01AtanDown ^ 2) 4 2 = q11EdgeS002G034082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge8 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (-11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P01AtanH4 = N3.frac (13190564089048166672993855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24705d45a48005c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11957769634750472086009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11957769634750472086009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH5) = N3.frac (-11957769634750472086009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11957769634750472086009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13190564089048166672993855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH5)) = N3.frac (13190564089048166672993855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13190564089048166672993855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13190564089048166672993855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH5)) = q11EdgeS002G034082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P01AtanDown ^ 2) 4 1 q11EdgeS002G034082P01AtanH5 q11EdgeS002G034082P01AtanH4 q11EdgeS002G034082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e953cde3ef740b13 : q11EdgeS002G034082P01AtanH3 = N3.frac (143584554008654637575292117671278313773847702431759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanH3_exact : hsum (-q11EdgeS002G034082P01AtanDown ^ 2) 3 3 = q11EdgeS002G034082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge8 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (-11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P01AtanH3 = N3.frac (143584554008654637575292117671278313773847702431759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e953cde3ef740b13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P01AtanH4 = N3.frac (13190564089048166672993855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24705d45a48005c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11957769634750472086009 : Int) * (13190564089048166672993855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-157729726729250189553240109661957881727088474695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH4) = N3.frac (-157729726729250189553240109661957881727088474695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-157729726729250189553240109661957881727088474695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143584554008654637575292117671278313773847702431759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH4)) = N3.frac (143584554008654637575292117671278313773847702431759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143584554008654637575292117671278313773847702431759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143584554008654637575292117671278313773847702431759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH4)) = q11EdgeS002G034082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P01AtanDown ^ 2) 3 2 q11EdgeS002G034082P01AtanH4 q11EdgeS002G034082P01AtanH3 q11EdgeS002G034082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9e0d16bb393a4b7f : q11EdgeS002G034082P01AtanH2 = N3.frac (1215840260791700942410441915803492791649676643899990841729670897102279705613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanH2_exact : hsum (-q11EdgeS002G034082P01AtanDown ^ 2) 2 4 = q11EdgeS002G034082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge8 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (-11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P01AtanH2 = N3.frac (1215840260791700942410441915803492791649676643899990841729670897102279705613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e0d16bb393a4b7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P01AtanH3 = N3.frac (143584554008654637575292117671278313773847702431759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e953cde3ef740b13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11957769634750472086009 : Int) * (143584554008654637575292117671278313773847702431759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1716951019943879598156650442269947963753939326962619249720440078701159831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH3) = N3.frac (-1716951019943879598156650442269947963753939326962619249720440078701159831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1716951019943879598156650442269947963753939326962619249720440078701159831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215840260791700942410441915803492791649676643899990841729670897102279705613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH3)) = N3.frac (1215840260791700942410441915803492791649676643899990841729670897102279705613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215840260791700942410441915803492791649676643899990841729670897102279705613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215840260791700942410441915803492791649676643899990841729670897102279705613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH3)) = q11EdgeS002G034082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P01AtanDown ^ 2) 2 3 q11EdgeS002G034082P01AtanH3 q11EdgeS002G034082P01AtanH2 q11EdgeS002G034082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6bd59398af8327fa : q11EdgeS002G034082P01AtanH1 = N3.frac (2452526288737449048661115231140430846029780753604910079821421945952311742536868838276778435875676763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanH1_exact : hsum (-q11EdgeS002G034082P01AtanDown ^ 2) 1 5 = q11EdgeS002G034082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge8 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (-11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P01AtanH1 = N3.frac (2452526288737449048661115231140430846029780753604910079821421945952311742536868838276778435875676763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bd59398af8327fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P01AtanH2 = N3.frac (1215840260791700942410441915803492791649676643899990841729670897102279705613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e0d16bb393a4b7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11957769634750472086009 : Int) * (1215840260791700942410441915803492791649676643899990841729670897102279705613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14538737751202096505134839485401846336342969717023869467411111082352040739770996999742774536068517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH2) = N3.frac (-14538737751202096505134839485401846336342969717023869467411111082352040739770996999742774536068517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14538737751202096505134839485401846336342969717023869467411111082352040739770996999742774536068517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452526288737449048661115231140430846029780753604910079821421945952311742536868838276778435875676763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH2)) = N3.frac (2452526288737449048661115231140430846029780753604910079821421945952311742536868838276778435875676763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452526288737449048661115231140430846029780753604910079821421945952311742536868838276778435875676763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452526288737449048661115231140430846029780753604910079821421945952311742536868838276778435875676763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH2)) = q11EdgeS002G034082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P01AtanDown ^ 2) 1 4 q11EdgeS002G034082P01AtanH2 q11EdgeS002G034082P01AtanH1 q11EdgeS002G034082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_021414793e58740f : q11EdgeS002G034082P01AtanH0 = N3.frac (8918169083187246326205157154492464149696060449065086063914550758011105814495362339624476721353164599751927748760656845838973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanH0_exact : hsum (-q11EdgeS002G034082P01AtanDown ^ 2) 0 6 = q11EdgeS002G034082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge8 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (-11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P01AtanH0 = N3.frac (8918169083187246326205157154492464149696060449065086063914550758011105814495362339624476721353164599751927748760656845838973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_021414793e58740f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P01AtanH1 = N3.frac (2452526288737449048661115231140430846029780753604910079821421945952311742536868838276778435875676763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bd59398af8327fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11957769634750472086009 : Int) * (2452526288737449048661115231140430846029780753604910079821421945952311742536868838276778435875676763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-29326744383891936952602776497971994856370123088173408043683912402238195792992399767244427762512986173476742124913218708867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH1) = N3.frac (-29326744383891936952602776497971994856370123088173408043683912402238195792992399767244427762512986173476742124913218708867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-29326744383891936952602776497971994856370123088173408043683912402238195792992399767244427762512986173476742124913218708867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8918169083187246326205157154492464149696060449065086063914550758011105814495362339624476721353164599751927748760656845838973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH1)) = N3.frac (8918169083187246326205157154492464149696060449065086063914550758011105814495362339624476721353164599751927748760656845838973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8918169083187246326205157154492464149696060449065086063914550758011105814495362339624476721353164599751927748760656845838973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8918169083187246326205157154492464149696060449065086063914550758011105814495362339624476721353164599751927748760656845838973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P01AtanDown ^ 2)) * q11EdgeS002G034082P01AtanH1)) = q11EdgeS002G034082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P01AtanDown ^ 2) 0 5 q11EdgeS002G034082P01AtanH1 q11EdgeS002G034082P01AtanH0 q11EdgeS002G034082P01AtanH1_exact hBridge33
theorem q11EdgeS002G034082P01AtanP0_exact : (q11EdgeS002G034082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G034082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f19833b05acebd50 : q11EdgeS002G034082P01AtanP1 = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanP1_exact : (q11EdgeS002G034082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G034082P01AtanP1 = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f19833b05acebd50
  have hBridge2 : q11EdgeS002G034082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge10 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11957769634750472086009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P01AtanP0 * (q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11957769634750472086009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11957769634750472086009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P01AtanP0 * (q11EdgeS002G034082P01AtanDown ^ 2)) = q11EdgeS002G034082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P01AtanDown ^ 2) 0 q11EdgeS002G034082P01AtanP0 q11EdgeS002G034082P01AtanP1 q11EdgeS002G034082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4b53ed8278e01da1 : q11EdgeS002G034082P01AtanP2 = N3.frac (142988254637760438599049321253290699893548081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanP2_exact : (q11EdgeS002G034082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G034082P01AtanP2 = N3.frac (142988254637760438599049321253290699893548081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b53ed8278e01da1
  have hBridge2 : q11EdgeS002G034082P01AtanP1 = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f19833b05acebd50
  have hBridge3 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge10 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11957769634750472086009 : Int) * (11957769634750472086009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (142988254637760438599049321253290699893548081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P01AtanP1 * (q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (142988254637760438599049321253290699893548081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142988254637760438599049321253290699893548081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (142988254637760438599049321253290699893548081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P01AtanP1 * (q11EdgeS002G034082P01AtanDown ^ 2)) = q11EdgeS002G034082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P01AtanDown ^ 2) 1 q11EdgeS002G034082P01AtanP1 q11EdgeS002G034082P01AtanP2 q11EdgeS002G034082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0033555bd8fc095c : q11EdgeS002G034082P01AtanP3 = N3.frac (1709820609433380136179019619966353659446908925305562976588408898729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanP3_exact : (q11EdgeS002G034082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G034082P01AtanP3 = N3.frac (1709820609433380136179019619966353659446908925305562976588408898729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0033555bd8fc095c
  have hBridge2 : q11EdgeS002G034082P01AtanP2 = N3.frac (142988254637760438599049321253290699893548081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b53ed8278e01da1
  have hBridge3 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge10 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142988254637760438599049321253290699893548081 : Int) * (11957769634750472086009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1709820609433380136179019619966353659446908925305562976588408898729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P01AtanP2 * (q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (1709820609433380136179019619966353659446908925305562976588408898729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1709820609433380136179019619966353659446908925305562976588408898729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1709820609433380136179019619966353659446908925305562976588408898729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P01AtanP2 * (q11EdgeS002G034082P01AtanDown ^ 2)) = q11EdgeS002G034082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P01AtanDown ^ 2) 2 q11EdgeS002G034082P01AtanP2 q11EdgeS002G034082P01AtanP3 q11EdgeS002G034082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac4400fdf4d79020 : q11EdgeS002G034082P01AtanP4 = N3.frac (20445640964353019577842914053838017235495712639380987663084635060369439851625411058782561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanP4_exact : (q11EdgeS002G034082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G034082P01AtanP4 = N3.frac (20445640964353019577842914053838017235495712639380987663084635060369439851625411058782561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac4400fdf4d79020
  have hBridge2 : q11EdgeS002G034082P01AtanP3 = N3.frac (1709820609433380136179019619966353659446908925305562976588408898729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0033555bd8fc095c
  have hBridge3 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge10 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1709820609433380136179019619966353659446908925305562976588408898729 : Int) * (11957769634750472086009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20445640964353019577842914053838017235495712639380987663084635060369439851625411058782561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P01AtanP3 * (q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (20445640964353019577842914053838017235495712639380987663084635060369439851625411058782561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20445640964353019577842914053838017235495712639380987663084635060369439851625411058782561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20445640964353019577842914053838017235495712639380987663084635060369439851625411058782561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P01AtanP3 * (q11EdgeS002G034082P01AtanDown ^ 2)) = q11EdgeS002G034082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P01AtanDown ^ 2) 3 q11EdgeS002G034082P01AtanP3 q11EdgeS002G034082P01AtanP4 q11EdgeS002G034082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec131e1c15fa6612 : q11EdgeS002G034082P01AtanP5 = N3.frac (244484264686550896788446569906717871919882378863690929698214348870867264836627757073122074621109319873621289049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanP5_exact : (q11EdgeS002G034082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G034082P01AtanP5 = N3.frac (244484264686550896788446569906717871919882378863690929698214348870867264836627757073122074621109319873621289049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ec131e1c15fa6612
  have hBridge2 : q11EdgeS002G034082P01AtanP4 = N3.frac (20445640964353019577842914053838017235495712639380987663084635060369439851625411058782561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac4400fdf4d79020
  have hBridge3 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge10 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20445640964353019577842914053838017235495712639380987663084635060369439851625411058782561 : Int) * (11957769634750472086009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (244484264686550896788446569906717871919882378863690929698214348870867264836627757073122074621109319873621289049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P01AtanP4 * (q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (244484264686550896788446569906717871919882378863690929698214348870867264836627757073122074621109319873621289049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (244484264686550896788446569906717871919882378863690929698214348870867264836627757073122074621109319873621289049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (244484264686550896788446569906717871919882378863690929698214348870867264836627757073122074621109319873621289049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P01AtanP4 * (q11EdgeS002G034082P01AtanDown ^ 2)) = q11EdgeS002G034082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P01AtanDown ^ 2) 4 q11EdgeS002G034082P01AtanP4 q11EdgeS002G034082P01AtanP5 q11EdgeS002G034082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b57aa62ad9c34e8 : q11EdgeS002G034082P01AtanP6 = N3.frac (2923486516443135457928046861702184337537206196710282238894291708030810257947598794501404148919079908266391037397256747111474577815441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanP6_exact : (q11EdgeS002G034082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G034082P01AtanP6 = N3.frac (2923486516443135457928046861702184337537206196710282238894291708030810257947598794501404148919079908266391037397256747111474577815441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b57aa62ad9c34e8
  have hBridge2 : q11EdgeS002G034082P01AtanP5 = N3.frac (244484264686550896788446569906717871919882378863690929698214348870867264836627757073122074621109319873621289049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ec131e1c15fa6612
  have hBridge3 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109351587253 : Int) * (109351587253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11957769634750472086009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P01AtanDown ^ 2) = (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanDown) := pow_two q11EdgeS002G034082P01AtanDown
  have hBridge10 : (q11EdgeS002G034082P01AtanDown ^ 2) = N3.frac (11957769634750472086009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (244484264686550896788446569906717871919882378863690929698214348870867264836627757073122074621109319873621289049 : Int) * (11957769634750472086009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2923486516443135457928046861702184337537206196710282238894291708030810257947598794501404148919079908266391037397256747111474577815441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P01AtanP5 * (q11EdgeS002G034082P01AtanDown ^ 2)) = N3.frac (2923486516443135457928046861702184337537206196710282238894291708030810257947598794501404148919079908266391037397256747111474577815441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2923486516443135457928046861702184337537206196710282238894291708030810257947598794501404148919079908266391037397256747111474577815441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2923486516443135457928046861702184337537206196710282238894291708030810257947598794501404148919079908266391037397256747111474577815441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P01AtanP5 * (q11EdgeS002G034082P01AtanDown ^ 2)) = q11EdgeS002G034082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P01AtanDown ^ 2) 5 q11EdgeS002G034082P01AtanP5 q11EdgeS002G034082P01AtanP6 q11EdgeS002G034082P01AtanP5_exact hBridge19
def q11EdgeS002G034082P01AtanSeries : QI := ⟨((15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227 : Rat) / (45045 * 2 ^ 520)), ((15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G034082P01AtanShifted : QI := ⟨((15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227 : Rat) / (45045 * 2 ^ 520)), ((15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G034082P01AtanPositive : QI := ⟨((4339944262795404861984028959710405481778457744153407447113414881419848530978288742024594401329193381755505507032572472494461070396286811325031172480202205666674641264544436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4339944262798129215799219932884490891248987224966917944080263504429087976351792286632241279323780317235913756359514984752008707380421990721288808227545463463728044980840312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G034082P01AtanValue : QI := ⟨((1618115654967 : Rat) / 1099511627776), ((1618115654969 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3cea792bc16dd5db : q11EdgeS002G034082P01AtanSeries.lo = N3.frac (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5124acd1fff6ffcf : q11EdgeS002G034082P01AtanSeries.hi = N3.frac (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanSeries_exact : atser q11EdgeS002G034082P01AtanRatio = q11EdgeS002G034082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082P01AtanRatio q11EdgeS002G034082P01AtanDown q11EdgeS002G034082P01AtanUp q11EdgeS002G034082P01AtanH0 q11EdgeS002G034082P01AtanP6 q11EdgeS002G034082P01AtanSeries
    q11EdgeS002G034082P01AtanDown_exact q11EdgeS002G034082P01AtanUp_exact q11EdgeS002G034082P01AtanH0_exact q11EdgeS002G034082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P01AtanDown = N3.frac (109351587253) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082P01AtanUp = N3.frac (54675793627) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G034082P01AtanH0 = N3.frac (8918169083187246326205157154492464149696060449065086063914550758011105814495362339624476721353164599751927748760656845838973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_021414793e58740f
  have hBridge7 : q11EdgeS002G034082P01AtanP6 = N3.frac (2923486516443135457928046861702184337537206196710282238894291708030810257947598794501404148919079908266391037397256747111474577815441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b57aa62ad9c34e8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (109351587253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109351587253 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G034082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (109351587253 : Int) * (8918169083187246326205157154492464149696060449065086063914550758011105814495362339624476721353164599751927748760656845838973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (975215944637157181976826942958059894396463207626303120994106331950948726216805247045296185449517946957443749373552829691352225997411169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanH0) = N3.frac (975215944637157181976826942958059894396463207626303120994106331950948726216805247045296185449517946957443749373552829691352225997411169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (109351587253 : Int) * (2923486516443135457928046861702184337537206196710282238894291708030810257947598794501404148919079908266391037397256747111474577815441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (319687890885800546240516926993299234686889806553416709808705329954365548734244286278757912421540972225271495493363307204603368013476534642173573 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanP6) = N3.frac (319687890885800546240516926993299234686889806553416709808705329954365548734244286278757912421540972225271495493363307204603368013476534642173573) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (319687890885800546240516926993299234686889806553416709808705329954365548734244286278757912421540972225271495493363307204603368013476534642173573 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (319687890885800546240516926993299234686889806553416709808705329954365548734244286278757912421540972225271495493363307204603368013476534642173573 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanP6) / (13 : Rat)) = N3.frac (319687890885800546240516926993299234686889806553416709808705329954365548734244286278757912421540972225271495493363307204603368013476534642173573) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((975215944637157181976826942958059894396463207626303120994106331950948726216805247045296185449517946957443749373552829691352225997411169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (319687890885800546240516926993299234686889806553416709808705329954365548734244286278757912421540972225271495493363307204603368013476534642173573 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanH0) - ((q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanP6) / (13 : Rat))) = N3.frac (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((975215944637157181976826942958059894396463207626303120994106331950948726216805247045296185449517946957443749373552829691352225997411169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (319687890885800546240516926993299234686889806553416709808705329954365548734244286278757912421540972225271495493363307204603368013476534642173573 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15326528557233598696996114126398389553449930870102224257081242649255256664462947533023024611387237632929394272025018013213040769377872989073724571520834195267117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanH0) + ((q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanP6) / (13 : Rat))) = N3.frac (15326528557233598696996114126398389553449930870102224257081242649255256664462947533023024611387237632929394272025018013213040769377872989073724571520834195267117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54675793627 : Int) * 1099511627776 - (109351587253 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G034082P01AtanUp - q11EdgeS002G034082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15326528557233598696996114126398389553449930870102224257081242649255256664462947533023024611387237632929394272025018013213040769377872989073724571520834195267117 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanH0) + ((q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P01AtanUp - q11EdgeS002G034082P01AtanDown)) = N3.frac (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G034082P01AtanSeries.lo = N3.frac (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cea792bc16dd5db
  have hBridge52 : q11EdgeS002G034082P01AtanSeries.hi = N3.frac (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5124acd1fff6ffcf
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanH0) - ((q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanP6) / (13 : Rat))) = q11EdgeS002G034082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanH0) + ((q11EdgeS002G034082P01AtanDown * q11EdgeS002G034082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P01AtanUp - q11EdgeS002G034082P01AtanDown)) = q11EdgeS002G034082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c3b4c9f524aa61be : q11EdgeS002G034082P01AtanShifted.lo = N3.frac (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6acf6916bb7d211b : q11EdgeS002G034082P01AtanShifted.hi = N3.frac (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanShifted_exact : atanS q11EdgeS002G034082P01AtanReduced = q11EdgeS002G034082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082P01AtanReduced q11EdgeS002G034082P01AtanRatio q11EdgeS002G034082P01AtanIndex q11EdgeS002G034082P01AtanSeries q11EdgeS002G034082P01AtanShifted
    q11EdgeS002G034082P01AtanIndex_exact q11EdgeS002G034082P01AtanRatio_exact q11EdgeS002G034082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P01AtanSeries.lo = N3.frac (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cea792bc16dd5db
  have hBridge5 : q11EdgeS002G034082P01AtanSeries.hi = N3.frac (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5124acd1fff6ffcf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G034082P01AtanSeries.lo) = N3.frac (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G034082P01AtanSeries.hi) = N3.frac (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G034082P01AtanShifted.lo = N3.frac (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3b4c9f524aa61be
  have hBridge17 : q11EdgeS002G034082P01AtanShifted.hi = N3.frac (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6acf6916bb7d211b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G034082P01AtanSeries.lo) = q11EdgeS002G034082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G034082P01AtanSeries.hi) = q11EdgeS002G034082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G034082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b8061b76b12f1980 : q11EdgeS002G034082P01AtanPositive.lo = N3.frac (4339944262795404861984028959710405481778457744153407447113414881419848530978288742024594401329193381755505507032572472494461070396286811325031172480202205666674641264544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5292b02e99714a1f : q11EdgeS002G034082P01AtanPositive.hi = N3.frac (4339944262798129215799219932884490891248987224966917944080263504429087976351792286632241279323780317235913756359514984752008707380421990721288808227545463463728044980840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G034082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P01AtanPositive_exact : atanP q11EdgeS002G034082P01AtanMagnitude = q11EdgeS002G034082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082P01AtanMagnitude q11EdgeS002G034082P01AtanReduced q11EdgeS002G034082P01AtanShifted q11EdgeS002G034082P01AtanPositive
    q11EdgeS002G034082P01AtanReduced_exact q11EdgeS002G034082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P01AtanMagnitude = N3.frac (45252868700745248449) (4500609993750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4500609993750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4500609993749999999 rfl
  have hInt7 : (1 : Int) * 4500609993750000000 < (45252868700745248449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40752258706995248448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082P01AtanShifted.lo = N3.frac (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3b4c9f524aa61be
  have hBridge24 : q11EdgeS002G034082P01AtanShifted.hi = N3.frac (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6acf6916bb7d211b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15326528557374217860445097996460973600665964046344669860417586274745707389709272402998160953745556821341889267865912417325404530706198443138198112332456036245037 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4339944262795404861984028959710405481778457744153407447113414881419848530978288742024594401329193381755505507032572472494461070396286811325031172480202205666674641264544436807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P01AtanShifted.hi) = N3.frac (4339944262795404861984028959710405481778457744153407447113414881419848530978288742024594401329193381755505507032572472494461070396286811325031172480202205666674641264544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15326528557231383259912275528612942771145867306405844110721827471456282336526363779770296298483325840596312993087496881749271761658945087733391179135763932406227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4339944262798129215799219932884490891248987224966917944080263504429087976351792286632241279323780317235913756359514984752008707380421990721288808227545463463728044980840312249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P01AtanShifted.lo) = N3.frac (4339944262798129215799219932884490891248987224966917944080263504429087976351792286632241279323780317235913756359514984752008707380421990721288808227545463463728044980840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082P01AtanPositive.lo = N3.frac (4339944262795404861984028959710405481778457744153407447113414881419848530978288742024594401329193381755505507032572472494461070396286811325031172480202205666674641264544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8061b76b12f1980
  have hBridge46 : q11EdgeS002G034082P01AtanPositive.hi = N3.frac (4339944262798129215799219932884490891248987224966917944080263504429087976351792286632241279323780317235913756359514984752008707380421990721288808227545463463728044980840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5292b02e99714a1f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4339944262795404861984028959710405481778457744153407447113414881419848530978288742024594401329193381755505507032572472494461070396286811325031172480202205666674641264544436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4339944262795404861984028959710405481778457744153407447113414881419848530978288742024594401329193381755505507032572472494461070396286811325031172480202205666674641264544436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P01AtanShifted.hi) = q11EdgeS002G034082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4339944262798129215799219932884490891248987224966917944080263504429087976351792286632241279323780317235913756359514984752008707380421990721288808227545463463728044980840312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4339944262798129215799219932884490891248987224966917944080263504429087976351792286632241279323780317235913756359514984752008707380421990721288808227545463463728044980840312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P01AtanShifted.lo) = q11EdgeS002G034082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082P01AtanValue_exact : atanI q11EdgeS002G034082P01AtanArgument = q11EdgeS002G034082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082P01AtanArgument q11EdgeS002G034082P01AtanMagnitude q11EdgeS002G034082P01AtanPositive q11EdgeS002G034082P01AtanValue
    q11EdgeS002G034082P01AtanMagnitude_exact q11EdgeS002G034082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P01AtanArgument = N3.frac (45252868700745248449) (4500609993750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4500609993750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4500609993749999999 rfl
  have hInt7 : (0 : Int) * 4500609993750000000 ≤ (45252868700745248449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45252868700745248449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P01AtanPositive.lo = N3.frac (4339944262795404861984028959710405481778457744153407447113414881419848530978288742024594401329193381755505507032572472494461070396286811325031172480202205666674641264544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8061b76b12f1980
  have hBridge10 : q11EdgeS002G034082P01AtanPositive.hi = N3.frac (4339944262798129215799219932884490891248987224966917944080263504429087976351792286632241279323780317235913756359514984752008707380421990721288808227545463463728044980840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5292b02e99714a1f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1618115654967 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4339944262795404861984028959710405481778457744153407447113414881419848530978288742024594401329193381755505507032572472494461070396286811325031172480202205666674641264544436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1752397639616271355115858903332425788828363684866146938133157437257006241077652128106740432172639715258158999479884913722077733898721295769216014159685760960112748749737951232 rfl
  have hInt13 : (4339944262795404861984028959710405481778457744153407447113414881419848530978288742024594401329193381755505507032572472494461070396286811325031172480202205666674641264544436807 : Int) * 1099511627776 < ((1618115654967 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1196599959037362855579023694539558287403609134414050130712339756260800696103319178387597594003767339919074814250633954250126092523466854832527656345583077439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G034082P01AtanPositive.lo) = N3.frac (1618115654967) 1099511627776 := root129_rdn_cert (1618115654967 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1618115654969 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4339944262798129215799219932884490891248987224966917944080263504429087976351792286632241279323780317235913756359514984752008707380421990721288808227545463463728044980840312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1798858738941019935361174292453797462455478078468390063160690314107513935556326902445158352803395434565943251220400928038684493081543148398143991511408699065878453218101428223 rfl
  have hInt17 : (4339944262798129215799219932884490891248987224966917944080263504429087976351792286632241279323780317235913756359514984752008707380421990721288808227545463463728044980840312249 : Int) * 1099511627776 ≤ (1618115654969 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1150138859712614275333708305418186613776494740811807005684806879410293001624644404049179673373011620611290562510117939933519333340645002203599678993860139334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G034082P01AtanPositive.hi) = N3.frac (1618115654969) 1099511627776 := root129_rup_cert (1618115654969 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082P01AtanValue.lo = N3.frac (1618115654967) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G034082P01AtanValue.hi = N3.frac (1618115654969) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1618115654967 : Int) * 1099511627776 = (1618115654967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082P01AtanPositive.lo) = q11EdgeS002G034082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1618115654969 : Int) * 1099511627776 = (1618115654969 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082P01AtanPositive.hi) = q11EdgeS002G034082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082P01 : EV := ⟨⟨((-331164527817 : Rat) / 1099511627776), ((-165582263907 : Rat) / 549755813888)⟩, ⟨((1547931803913 : Rat) / 2199023255552), ((1547931803915 : Rat) / 2199023255552)⟩, ⟨((1618115654967 : Rat) / 1099511627776), ((1618115654969 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G034082P01AtU_exact : edge q11EdgeS002G034082P01U q11EdgeS002G034082Y = q11EdgeS002G034082P01 := by
  refine q11Edge082_exact q11EdgeS002G034082P01U q11EdgeS002G034082Y q11EdgeS002G034082P01LogArgument q11EdgeS002G034082P01AtanArgument q11EdgeS002G034082P01LogValue q11EdgeS002G034082P01AtanValue q11EdgeS002G034082P01
    q11EdgeS002G034082P01LogArgument_exact q11EdgeS002G034082P01AtanArgument_exact q11EdgeS002G034082P01LogValue_exact q11EdgeS002G034082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P01U = N3.frac (316770080905216739143) (157461289213220222500) := rfl
  have hBridge5 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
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
  have hInt17 : 0 < (157461289213220222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157461289213220222499 rfl
  have hInt18 : (0 : Int) * 157461289213220222500 ≤ (316770080905216739143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316770080905216739143 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082P01LogValue.lo = N3.frac (1547931803913) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G034082P01LogValue.hi = N3.frac (1547931803915) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1547931803913 : Int) * (2199023255552 : Int) = (1547931803913 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.lo) = N3.frac (1547931803913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1547931803915 : Int) * (2199023255552 : Int) = (1547931803915 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.hi) = N3.frac (1547931803915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082P01AtanValue.lo = N3.frac (1618115654967) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G034082P01AtanValue.hi = N3.frac (1618115654969) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1547931803913 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-651091451639 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.lo) - (1 : Rat)) = N3.frac (-651091451639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (316770080905216739143 : Int) * (-651091451639 : Int) * (346261036829070554359471800320000 : Int) = (-206246291812381041856537862805377 : Int) * 157461289213220222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.lo) - (1 : Rat))) = N3.frac (-206246291812381041856537862805377) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (1618115654967 : Int) * (2164131480181690964746698752 : Int) = (637219405181433114814921875 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082P01AtanValue.lo) = N3.frac (637219405181433114814921875) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-206246291812381041856537862805377 : Int) * 2164131480181690964746698752 + (637219405181433114814921875 : Int) * 346261036829070554359471800320000) * (346261036829070554359471800320000 : Int) = (-104291186983351743486150362805377 : Int) * 346261036829070554359471800320000 * 2164131480181690964746698752 := rfl
  have hBridge57 : ((q11EdgeS002G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P01AtanValue.lo)) = N3.frac (-104291186983351743486150362805377) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1547931803915 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-651091451637 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.hi) - (1 : Rat)) = N3.frac (-651091451637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (316770080905216739143 : Int) * (-651091451637 : Int) * (346261036829070554359471800320000 : Int) = (-206246291811747501694727429327091 : Int) * 157461289213220222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.hi) - (1 : Rat))) = N3.frac (-206246291811747501694727429327091) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (1618115654969 : Int) * (2164131480181690964746698752 : Int) = (637219405182220721563828125 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082P01AtanValue.hi) = N3.frac (637219405182220721563828125) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-206246291811747501694727429327091 : Int) * 2164131480181690964746698752 + (637219405182220721563828125 : Int) * 346261036829070554359471800320000) * (346261036829070554359471800320000 : Int) = (-104291186982592186244514929327091 : Int) * 346261036829070554359471800320000 * 2164131480181690964746698752 := rfl
  have hBridge77 : ((q11EdgeS002G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P01AtanValue.hi)) = N3.frac (-104291186982592186244514929327091) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346261036829070554359471800320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-331164527817 : Int) * 346261036829070554359471800320000 ≤ (-104291186983351743486150362805377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167738580608119314466678346088448 rfl
  have hInt80 : (-104291186983351743486150362805377 : Int) * 1099511627776 < ((-331164527817 : Int)+1) * 346261036829070554359471800320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178522456220951239892793454231551 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P01AtanValue.lo))) = N3.frac (-331164527817) 1099511627776 := root129_rdn_cert (-331164527817 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346261036829070554359471800320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-331164527814 : Int)-1) * 346261036829070554359471800320000 < (-104291186982592186244514929327091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310358526089602229817340155920383 rfl
  have hInt84 : (-104291186982592186244514929327091 : Int) * 1099511627776 ≤ (-331164527814 : Int) * 346261036829070554359471800320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35902510739468324542131644399616 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P01AtanValue.hi))) = N3.frac (-331164527814) 1099511627776 := root129_rup_cert (-331164527814 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082P01.g.lo = N3.frac (-331164527817) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-331164527817 : Int) * 1099511627776 = (-331164527817 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P01AtanValue.lo))) = q11EdgeS002G034082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082P01.g.hi = N3.frac (-165582263907) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-331164527814 : Int) * 549755813888 = (-165582263907 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P01AtanValue.hi))) = q11EdgeS002G034082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082P01.l.lo = N3.frac (1547931803913) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1547931803913 : Int) * 2199023255552 = (1547931803913 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.lo) = q11EdgeS002G034082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082P01.l.hi = N3.frac (1547931803915) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1547931803915 : Int) * 2199023255552 = (1547931803915 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P01LogValue.hi) = q11EdgeS002G034082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082P01.a.lo = N3.frac (1618115654967) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1618115654967 : Int) * 1099511627776 = (1618115654967 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G034082P01AtanValue.lo = q11EdgeS002G034082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082P01.a.hi = N3.frac (1618115654969) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1618115654969 : Int) * 1099511627776 = (1618115654969 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G034082P01AtanValue.hi = q11EdgeS002G034082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082P01_exact : edge (q11EdgeS002G034082X - pinnedEdge 1) q11EdgeS002G034082Y = q11EdgeS002G034082P01 := by
  rw [q11EdgeS002G034082P01U_exact]
  exact q11EdgeS002G034082P01AtU_exact

end Li2Lean.P0.Q11Data
end
