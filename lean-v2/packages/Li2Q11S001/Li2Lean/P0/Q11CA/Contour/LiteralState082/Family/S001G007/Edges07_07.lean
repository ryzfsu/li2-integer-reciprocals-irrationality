/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G007.Coordinates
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
def q11EdgeS001G007082P07U : Rat := ((799816210072111542923 : Rat) / 625830293230778275625)
def q11EdgeS001G007082P07LogArgument : Rat := ((642427307851318783924216500782735671383929 : Rat) / 391663555925321920758115628750448469140625)
def q11EdgeS001G007082P07AtanArgument : Rat := ((799816210072111542923 : Rat) / 52166444743750000000)
theorem q11EdgeS001G007082P07U_exact : q11EdgeS001G007082X - pinnedEdge 7 = q11EdgeS001G007082P07U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625830293230778275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 32 - (36 : Int) * 5006642345846226205000) * (625830293230778275625 : Int) = (799816210072111542923 : Int) * 5006642345846226205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G007082X - pinnedEdge 7) = N3.frac (799816210072111542923) (625830293230778275625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082P07U = N3.frac (799816210072111542923) (625830293230778275625) := rfl
  have hInt9 : (625830293230778275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625830293230778275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (799816210072111542923 : Int) * 625830293230778275625 = (799816210072111542923 : Int) * 625830293230778275625 := rfl
  have hBridge12 : (q11EdgeS001G007082X - pinnedEdge 7) = q11EdgeS001G007082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082P07LogArgument_exact : q11EdgeS001G007082P07U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082P07LogArgument := by
  have hBridge1 : q11EdgeS001G007082P07U = N3.frac (799816210072111542923) (625830293230778275625) := rfl
  have hInt2 : (625830293230778275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625830293230778275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391663555925321920758115628750448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (799816210072111542923 : Int) * (799816210072111542923 : Int) * (391663555925321920758115628750448469140625 : Int) = (639705969894116061921052438282735671383929 : Int) * 625830293230778275625 * 625830293230778275625 := rfl
  have hBridge6 : (q11EdgeS001G007082P07U * q11EdgeS001G007082P07U) = N3.frac (639705969894116061921052438282735671383929) (391663555925321920758115628750448469140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07U ^ 2) = (q11EdgeS001G007082P07U * q11EdgeS001G007082P07U) := pow_two q11EdgeS001G007082P07U
  have hBridge8 : (q11EdgeS001G007082P07U ^ 2) = N3.frac (639705969894116061921052438282735671383929) (391663555925321920758115628750448469140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt10 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002658703168824117140776009601148081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83466311590000000 : Int) * (83466311590000000 : Int) * (1002658703168824117140776009601148081 : Int) = (6966625170438968328100000000000000 : Int) * 1001328469169245241 * 1001328469169245241 := rfl
  have hBridge14 : (q11EdgeS001G007082Y * q11EdgeS001G007082Y) = N3.frac (6966625170438968328100000000000000) (1002658703168824117140776009601148081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G007082Y ^ 2) = (q11EdgeS001G007082Y * q11EdgeS001G007082Y) := pow_two q11EdgeS001G007082Y
  have hBridge16 : (q11EdgeS001G007082Y ^ 2) = N3.frac (6966625170438968328100000000000000) (1002658703168824117140776009601148081) := hBridge15.trans hBridge14
  have hInt17 : (391663555925321920758115628750448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002658703168824117140776009601148081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391663555925321920758115628750448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((639705969894116061921052438282735671383929 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 391663555925321920758115628750448469140625) * (391663555925321920758115628750448469140625 : Int) = (642427307851318783924216500782735671383929 : Int) * 391663555925321920758115628750448469140625 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082P07U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (642427307851318783924216500782735671383929) (391663555925321920758115628750448469140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082P07LogArgument = N3.frac (642427307851318783924216500782735671383929) (391663555925321920758115628750448469140625) := rfl
  have hInt23 : (391663555925321920758115628750448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391663555925321920758115628750448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (642427307851318783924216500782735671383929 : Int) * 391663555925321920758115628750448469140625 = (642427307851318783924216500782735671383929 : Int) * 391663555925321920758115628750448469140625 := rfl
  have hBridge26 : ((q11EdgeS001G007082P07U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082P07AtanArgument_exact : q11EdgeS001G007082P07U / q11EdgeS001G007082Y = q11EdgeS001G007082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G007082P07U = N3.frac (799816210072111542923) (625830293230778275625) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (625830293230778275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52166444743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (799816210072111542923 : Int) * 1001328469169245241 * (52166444743750000000 : Int) = (799816210072111542923 : Int) * 625830293230778275625 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082P07U / q11EdgeS001G007082Y) = N3.frac (799816210072111542923) (52166444743750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082P07AtanArgument = N3.frac (799816210072111542923) (52166444743750000000) := rfl
  have hInt10 : (52166444743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (52166444743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799816210072111542923 : Int) * 52166444743750000000 = (799816210072111542923 : Int) * 52166444743750000000 := rfl
  have hBridge13 : (q11EdgeS001G007082P07U / q11EdgeS001G007082Y) = q11EdgeS001G007082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082P07LogK : Int := 1
def q11EdgeS001G007082P07LogDown : Rat := ((901738602299 : Rat) / 1099511627776)
def q11EdgeS001G007082P07LogUp : Rat := ((225434650575 : Rat) / 274877906944)
def q11EdgeS001G007082P07LogY : Rat := ((-197773025477 : Rat) / 2001250230075)
theorem q11EdgeS001G007082P07LogK_exact : logRed q11EdgeS001G007082P07LogArgument = q11EdgeS001G007082P07LogK := by
  have hBridge1 : q11EdgeS001G007082P07LogArgument = N3.frac (642427307851318783924216500782735671383929) (391663555925321920758115628750448469140625) := rfl
  have hInt2 : (391663555925321920758115628750448469140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-105540635030857188412543446995638360130206 : Int) * 642427307851318783924216500782735671383929 + (173113339257737684916074613220812247662399 : Int) * 391663555925321920758115628750448469140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082P07LogArgument.num = (642427307851318783924216500782735671383929 : Int) ∧ q11EdgeS001G007082P07LogArgument.den = (391663555925321920758115628750448469140625 : Nat) := N3.canonical hInt2 (-105540635030857188412543446995638360130206) (173113339257737684916074613220812247662399) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 642427307851318783924216500782735671383929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (642427307851318783924216500782735671383929 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 642427307851318783924216500782735671383929 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391663555925321920758115628750448469140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391663555925321920758115628750448469140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391663555925321920758115628750448469140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (391663555925321920758115628750448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391663555925321920758115628750448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (642427307851318783924216500782735671383929 : Int) * 1 * (391663555925321920758115628750448469140625 : Int) = (642427307851318783924216500782735671383929 : Int) * 391663555925321920758115628750448469140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082P07LogArgument / pow2z (0 : Int)) = N3.frac (642427307851318783924216500782735671383929) (391663555925321920758115628750448469140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391663555925321920758115628750448469140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391663555925321920758115628750448469140624 rfl
  have hInt41 : (4 : Int) * 391663555925321920758115628750448469140625 < (642427307851318783924216500782735671383929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360627699852668668740186987346413137589286 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G007082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G007082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 642427307851318783924216500782735671383929 : Int) - (Nat.log2 391663555925321920758115628750448469140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G007082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G007082P07LogDown_exact : rdn (q11EdgeS001G007082P07LogArgument / pow2z q11EdgeS001G007082P07LogK) = q11EdgeS001G007082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G007082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P07LogArgument = N3.frac (642427307851318783924216500782735671383929) (391663555925321920758115628750448469140625) := rfl
  have hInt10 : (391663555925321920758115628750448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783327111850643841516231257500896938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642427307851318783924216500782735671383929 : Int) * 1 * (783327111850643841516231257500896938281250 : Int) = (642427307851318783924216500782735671383929 : Int) * 391663555925321920758115628750448469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P07LogArgument / pow2z q11EdgeS001G007082P07LogK) = N3.frac (642427307851318783924216500782735671383929) (783327111850643841516231257500896938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783327111850643841516231257500896938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901738602299 : Int) * 783327111850643841516231257500896938281250 ≤ (642427307851318783924216500782735671383929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244964208701662740150511297101155077818154 rfl
  have hInt18 : (642427307851318783924216500782735671383929 : Int) * 1099511627776 < ((901738602299 : Int)+1) * 783327111850643841516231257500896938281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538362903148981101365719960399741860463095 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082P07LogArgument / pow2z q11EdgeS001G007082P07LogK)) = N3.frac (901738602299) 1099511627776 := root129_rdn_cert (901738602299 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P07LogDown = N3.frac (901738602299) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901738602299 : Int) * 1099511627776 = (901738602299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082P07LogArgument / pow2z q11EdgeS001G007082P07LogK)) = q11EdgeS001G007082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P07LogUp_exact : rup (q11EdgeS001G007082P07LogArgument / pow2z q11EdgeS001G007082P07LogK) = q11EdgeS001G007082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G007082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P07LogArgument = N3.frac (642427307851318783924216500782735671383929) (391663555925321920758115628750448469140625) := rfl
  have hInt10 : (391663555925321920758115628750448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783327111850643841516231257500896938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642427307851318783924216500782735671383929 : Int) * 1 * (783327111850643841516231257500896938281250 : Int) = (642427307851318783924216500782735671383929 : Int) * 391663555925321920758115628750448469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P07LogArgument / pow2z q11EdgeS001G007082P07LogK) = N3.frac (642427307851318783924216500782735671383929) (783327111850643841516231257500896938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783327111850643841516231257500896938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901738602300 : Int)-1) * 783327111850643841516231257500896938281250 < (642427307851318783924216500782735671383929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244964208701662740150511297101155077818153 rfl
  have hInt18 : (642427307851318783924216500782735671383929 : Int) * 1099511627776 ≤ (901738602300 : Int) * 783327111850643841516231257500896938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 538362903148981101365719960399741860463096 rfl
  have hBridge19 : (rup (q11EdgeS001G007082P07LogArgument / pow2z q11EdgeS001G007082P07LogK)) = N3.frac (901738602300) 1099511627776 := root129_rup_cert (901738602300 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P07LogUp = N3.frac (225434650575) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901738602300 : Int) * 274877906944 = (225434650575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082P07LogArgument / pow2z q11EdgeS001G007082P07LogK)) = q11EdgeS001G007082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P07LogY_exact : logCoordinate q11EdgeS001G007082P07LogDown = q11EdgeS001G007082P07LogY := by
  have hBridge1 : q11EdgeS001G007082P07LogDown = N3.frac (901738602299) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((901738602299 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197773025477 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082P07LogDown - (1 : Rat)) = N3.frac (-197773025477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((901738602299 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001250230075 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082P07LogDown + (1 : Rat)) = N3.frac (2001250230075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197773025477 : Int) * 1099511627776 * (2001250230075 : Int) = (-197773025477 : Int) * 1099511627776 * (2001250230075 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082P07LogDown - (1 : Rat)) / (q11EdgeS001G007082P07LogDown + (1 : Rat))) = N3.frac (-197773025477) (2001250230075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082P07LogDown = ((q11EdgeS001G007082P07LogDown - (1 : Rat)) / (q11EdgeS001G007082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082P07LogDown = N3.frac (-197773025477) (2001250230075) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt23 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197773025477 : Int) * 2001250230075 = (-197773025477 : Int) * 2001250230075 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082P07LogDown = q11EdgeS001G007082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082P07LogH0 : Rat := ((79602097973404807834358722170012911520697680244198625148904796921533856187435296193175598679694509767433977932954269987188668 : Rat) / 79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125)
def q11EdgeS001G007082P07LogH1 : Rat := ((6642565780750204653298531834826482953465944121598352765435898892201646261109282726608615242657785967 : Rat) / 19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125)
def q11EdgeS001G007082P07LogH2 : Rat := ((996256627201781613424943398075252528021509729790596641162504013413896058848 : Rat) / 4946512311146322932790007053243249439007240096692221492913053736165283203125)
def q11EdgeS001G007082P07LogH3 : Rat := ((177791451090714244756357717681565296166741626850887 : Rat) / 1235083456671821913539064172923872458875638061328125)
def q11EdgeS001G007082P07LogH4 : Rat := ((4934117204842731066584404 : Rat) / 44055027317127644779561875)
def q11EdgeS001G007082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P07LogP1 : Rat := ((39114169606326091077529 : Rat) / 4005002483375240434505625)
def q11EdgeS001G007082P07LogP2 : Rat := ((1529918263992443758663051538157992024288745841 : Rat) / 16040044891841843032974859388621720245138156640625)
def q11EdgeS001G007082P07LogP3 : Rat := ((59841482461616420573999322735807246166942476820944413717119707306889 : Rat) / 64240419625276921205065026665496745961132988268730149258611087482666015625)
def q11EdgeS001G007082P07LogP4 : Rat := ((2340649894497652832742878637185552039729417041914367918515555007671162571765718528694797281 : Rat) / 257283040132301601961893375427978724891251415397259200863971091529470296460934591163598785400390625)
def q11EdgeS001G007082P07LogP5 : Rat := ((91552576962410464115026184983940305482116780237491467113899478310768170109842422691752296605986648237337509398649 : Rat) / 1030419214660199564132433647676277100009937834065019057544720788668677675786606691099501173426250028187531952762603759765625)
def q11EdgeS001G007082P07LogP6 : Rat := ((3581003023203945658456540022565425370868430515882747091378291199717419130477985528413976472690529301148086880160276530232148617226858321 : Rat) / 4126831513631664209457952662160465605780551423724351394769029194880249619971935118036793935608628745957046068839316161252291400446951389312744140625)
theorem q11EdgeS001G007082P07LogH6_exact : hsum (q11EdgeS001G007082P07LogY ^ 2) 6 0 = q11EdgeS001G007082P07LogH6 := by
  have hBridge1 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt2 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge6 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge8 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082P07LogH5_exact : hsum (q11EdgeS001G007082P07LogY ^ 2) 5 1 = q11EdgeS001G007082P07LogH5 := by
  have hBridge1 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt2 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge6 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge8 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39114169606326091077529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4005002483375240434505625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH6)) = q11EdgeS001G007082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P07LogY ^ 2) 5 0 q11EdgeS001G007082P07LogH6 q11EdgeS001G007082P07LogH5 q11EdgeS001G007082P07LogH6_exact hBridge32
theorem q11EdgeS001G007082P07LogH4_exact : hsum (q11EdgeS001G007082P07LogY ^ 2) 4 2 = q11EdgeS001G007082P07LogH4 := by
  have hBridge1 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt2 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge6 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge8 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P07LogH4 = N3.frac (4934117204842731066584404) (44055027317127644779561875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44055027317127644779561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39114169606326091077529 : Int) * (1 : Int) * (44055027317127644779561875 : Int) = (39114169606326091077529 : Int) * 4005002483375240434505625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH5) = N3.frac (39114169606326091077529) (44055027317127644779561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44055027317127644779561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44055027317127644779561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44055027317127644779561875 + (39114169606326091077529 : Int) * 9) * (44055027317127644779561875 : Int) = (4934117204842731066584404 : Int) * 9 * 44055027317127644779561875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH5)) = N3.frac (4934117204842731066584404) (44055027317127644779561875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44055027317127644779561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44055027317127644779561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4934117204842731066584404 : Int) * 44055027317127644779561875 = (4934117204842731066584404 : Int) * 44055027317127644779561875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH5)) = q11EdgeS001G007082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P07LogY ^ 2) 4 1 q11EdgeS001G007082P07LogH5 q11EdgeS001G007082P07LogH4 q11EdgeS001G007082P07LogH5_exact hBridge32
theorem q11EdgeS001G007082P07LogH3_exact : hsum (q11EdgeS001G007082P07LogY ^ 2) 3 3 = q11EdgeS001G007082P07LogH3 := by
  have hBridge1 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt2 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge6 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge8 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P07LogH3 = N3.frac (177791451090714244756357717681565296166741626850887) (1235083456671821913539064172923872458875638061328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P07LogH4 = N3.frac (4934117204842731066584404) (44055027317127644779561875) := rfl
  have hInt19 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44055027317127644779561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176440493810260273362723453274838922696519723046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39114169606326091077529 : Int) * (4934117204842731066584404 : Int) * (176440493810260273362723453274838922696519723046875 : Int) = (192993897207710199090609200960910495745986257716 : Int) * 4005002483375240434505625 * 44055027317127644779561875 := rfl
  have hBridge23 : ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH4) = N3.frac (192993897207710199090609200960910495745986257716) (176440493810260273362723453274838922696519723046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176440493810260273362723453274838922696519723046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1235083456671821913539064172923872458875638061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176440493810260273362723453274838922696519723046875 + (192993897207710199090609200960910495745986257716 : Int) * 7) * (1235083456671821913539064172923872458875638061328125 : Int) = (177791451090714244756357717681565296166741626850887 : Int) * 7 * 176440493810260273362723453274838922696519723046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH4)) = N3.frac (177791451090714244756357717681565296166741626850887) (1235083456671821913539064172923872458875638061328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1235083456671821913539064172923872458875638061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1235083456671821913539064172923872458875638061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177791451090714244756357717681565296166741626850887 : Int) * 1235083456671821913539064172923872458875638061328125 = (177791451090714244756357717681565296166741626850887 : Int) * 1235083456671821913539064172923872458875638061328125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH4)) = q11EdgeS001G007082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P07LogY ^ 2) 3 2 q11EdgeS001G007082P07LogH4 q11EdgeS001G007082P07LogH3 q11EdgeS001G007082P07LogH4_exact hBridge32
theorem q11EdgeS001G007082P07LogH2_exact : hsum (q11EdgeS001G007082P07LogY ^ 2) 2 4 = q11EdgeS001G007082P07LogH2 := by
  have hBridge1 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt2 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge6 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge8 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P07LogH2 = N3.frac (996256627201781613424943398075252528021509729790596641162504013413896058848) (4946512311146322932790007053243249439007240096692221492913053736165283203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P07LogH3 = N3.frac (177791451090714244756357717681565296166741626850887) (1235083456671821913539064172923872458875638061328125) := rfl
  have hInt19 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1235083456671821913539064172923872458875638061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4946512311146322932790007053243249439007240096692221492913053736165283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39114169606326091077529 : Int) * (177791451090714244756357717681565296166741626850887 : Int) * (4946512311146322932790007053243249439007240096692221492913053736165283203125 : Int) = (6954164972517026866941987426602640220061710452152342579893266180839418223 : Int) * 4005002483375240434505625 * 1235083456671821913539064172923872458875638061328125 := rfl
  have hBridge23 : ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH3) = N3.frac (6954164972517026866941987426602640220061710452152342579893266180839418223) (4946512311146322932790007053243249439007240096692221492913053736165283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4946512311146322932790007053243249439007240096692221492913053736165283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4946512311146322932790007053243249439007240096692221492913053736165283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4946512311146322932790007053243249439007240096692221492913053736165283203125 + (6954164972517026866941987426602640220061710452152342579893266180839418223 : Int) * 5) * (4946512311146322932790007053243249439007240096692221492913053736165283203125 : Int) = (996256627201781613424943398075252528021509729790596641162504013413896058848 : Int) * 5 * 4946512311146322932790007053243249439007240096692221492913053736165283203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH3)) = N3.frac (996256627201781613424943398075252528021509729790596641162504013413896058848) (4946512311146322932790007053243249439007240096692221492913053736165283203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4946512311146322932790007053243249439007240096692221492913053736165283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4946512311146322932790007053243249439007240096692221492913053736165283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (996256627201781613424943398075252528021509729790596641162504013413896058848 : Int) * 4946512311146322932790007053243249439007240096692221492913053736165283203125 = (996256627201781613424943398075252528021509729790596641162504013413896058848 : Int) * 4946512311146322932790007053243249439007240096692221492913053736165283203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH3)) = q11EdgeS001G007082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P07LogY ^ 2) 2 3 q11EdgeS001G007082P07LogH3 q11EdgeS001G007082P07LogH2 q11EdgeS001G007082P07LogH3_exact hBridge32
theorem q11EdgeS001G007082P07LogH1_exact : hsum (q11EdgeS001G007082P07LogY ^ 2) 1 5 = q11EdgeS001G007082P07LogH1 := by
  have hBridge1 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt2 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge6 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge8 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P07LogH1 = N3.frac (6642565780750204653298531834826482953465944121598352765435898892201646261109282726608615242657785967) (19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P07LogH2 = N3.frac (996256627201781613424943398075252528021509729790596641162504013413896058848) (4946512311146322932790007053243249439007240096692221492913053736165283203125) := rfl
  have hInt19 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4946512311146322932790007053243249439007240096692221492913053736165283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39114169606326091077529 : Int) * (996256627201781613424943398075252528021509729790596641162504013413896058848 : Int) * (19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 : Int) = (38967750687796869609935198841695681257157793068699943260640876278575318611961553409579750714426592 : Int) * 4005002483375240434505625 * 4946512311146322932790007053243249439007240096692221492913053736165283203125 := rfl
  have hBridge23 : ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH2) = N3.frac (38967750687796869609935198841695681257157793068699943260640876278575318611961553409579750714426592) (19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 + (38967750687796869609935198841695681257157793068699943260640876278575318611961553409579750714426592 : Int) * 3) * (19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 : Int) = (6642565780750204653298531834826482953465944121598352765435898892201646261109282726608615242657785967 : Int) * 3 * 19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH2)) = N3.frac (6642565780750204653298531834826482953465944121598352765435898892201646261109282726608615242657785967) (19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6642565780750204653298531834826482953465944121598352765435898892201646261109282726608615242657785967 : Int) * 19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 = (6642565780750204653298531834826482953465944121598352765435898892201646261109282726608615242657785967 : Int) * 19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH2)) = q11EdgeS001G007082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P07LogY ^ 2) 1 4 q11EdgeS001G007082P07LogH2 q11EdgeS001G007082P07LogH1 q11EdgeS001G007082P07LogH2_exact hBridge32
theorem q11EdgeS001G007082P07LogH0_exact : hsum (q11EdgeS001G007082P07LogY ^ 2) 0 6 = q11EdgeS001G007082P07LogH0 := by
  have hBridge1 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt2 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge6 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge8 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P07LogH0 = N3.frac (79602097973404807834358722170012911520697680244198625148904796921533856187435296193175598679694509767433977932954269987188668) (79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P07LogH1 = N3.frac (6642565780750204653298531834826482953465944121598352765435898892201646261109282726608615242657785967) (19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125) := rfl
  have hInt19 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39114169606326091077529 : Int) * (6642565780750204653298531834826482953465944121598352765435898892201646261109282726608615242657785967 : Int) * (79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 : Int) = (259818444569441396161331298939574819932467021192157717961296194045675151866580978514008325873257596994017570233780485235543 : Int) * 4005002483375240434505625 * 19810794090187223351065789907954361816626358985588958466525774047769212827491963519597106475830078125 := rfl
  have hBridge23 : ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH1) = N3.frac (259818444569441396161331298939574819932467021192157717961296194045675151866580978514008325873257596994017570233780485235543) (79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 + (259818444569441396161331298939574819932467021192157717961296194045675151866580978514008325873257596994017570233780485235543 : Int) * 1) * (79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 : Int) = (79602097973404807834358722170012911520697680244198625148904796921533856187435296193175598679694509767433977932954269987188668 : Int) * 1 * 79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH1)) = N3.frac (79602097973404807834358722170012911520697680244198625148904796921533856187435296193175598679694509767433977932954269987188668) (79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79602097973404807834358722170012911520697680244198625148904796921533856187435296193175598679694509767433977932954269987188668 : Int) * 79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 = (79602097973404807834358722170012911520697680244198625148904796921533856187435296193175598679694509767433977932954269987188668 : Int) * 79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P07LogY ^ 2) * q11EdgeS001G007082P07LogH1)) = q11EdgeS001G007082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P07LogY ^ 2) 0 5 q11EdgeS001G007082P07LogH1 q11EdgeS001G007082P07LogH0 q11EdgeS001G007082P07LogH1_exact hBridge32
theorem q11EdgeS001G007082P07LogP0_exact : (q11EdgeS001G007082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P07LogP0 := by
  have hBridge1 : q11EdgeS001G007082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082P07LogP1_exact : (q11EdgeS001G007082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P07LogP1 := by
  have hBridge1 : q11EdgeS001G007082P07LogP1 = N3.frac (39114169606326091077529) (4005002483375240434505625) := rfl
  have hBridge2 : q11EdgeS001G007082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt4 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge8 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge10 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39114169606326091077529 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 1 * 4005002483375240434505625 := rfl
  have hBridge15 : (q11EdgeS001G007082P07LogP0 * (q11EdgeS001G007082P07LogY ^ 2)) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39114169606326091077529 : Int) * 4005002483375240434505625 = (39114169606326091077529 : Int) * 4005002483375240434505625 := rfl
  have hBridge19 : (q11EdgeS001G007082P07LogP0 * (q11EdgeS001G007082P07LogY ^ 2)) = q11EdgeS001G007082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P07LogY ^ 2) 0 q11EdgeS001G007082P07LogP0 q11EdgeS001G007082P07LogP1 q11EdgeS001G007082P07LogP0_exact hBridge19
theorem q11EdgeS001G007082P07LogP2_exact : (q11EdgeS001G007082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P07LogP2 := by
  have hBridge1 : q11EdgeS001G007082P07LogP2 = N3.frac (1529918263992443758663051538157992024288745841) (16040044891841843032974859388621720245138156640625) := rfl
  have hBridge2 : q11EdgeS001G007082P07LogP1 = N3.frac (39114169606326091077529) (4005002483375240434505625) := rfl
  have hBridge3 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt4 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge8 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge10 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge9.trans hBridge8
  have hInt11 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16040044891841843032974859388621720245138156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39114169606326091077529 : Int) * (39114169606326091077529 : Int) * (16040044891841843032974859388621720245138156640625 : Int) = (1529918263992443758663051538157992024288745841 : Int) * 4005002483375240434505625 * 4005002483375240434505625 := rfl
  have hBridge15 : (q11EdgeS001G007082P07LogP1 * (q11EdgeS001G007082P07LogY ^ 2)) = N3.frac (1529918263992443758663051538157992024288745841) (16040044891841843032974859388621720245138156640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16040044891841843032974859388621720245138156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16040044891841843032974859388621720245138156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1529918263992443758663051538157992024288745841 : Int) * 16040044891841843032974859388621720245138156640625 = (1529918263992443758663051538157992024288745841 : Int) * 16040044891841843032974859388621720245138156640625 := rfl
  have hBridge19 : (q11EdgeS001G007082P07LogP1 * (q11EdgeS001G007082P07LogY ^ 2)) = q11EdgeS001G007082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P07LogY ^ 2) 1 q11EdgeS001G007082P07LogP1 q11EdgeS001G007082P07LogP2 q11EdgeS001G007082P07LogP1_exact hBridge19
theorem q11EdgeS001G007082P07LogP3_exact : (q11EdgeS001G007082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P07LogP3 := by
  have hBridge1 : q11EdgeS001G007082P07LogP3 = N3.frac (59841482461616420573999322735807246166942476820944413717119707306889) (64240419625276921205065026665496745961132988268730149258611087482666015625) := rfl
  have hBridge2 : q11EdgeS001G007082P07LogP2 = N3.frac (1529918263992443758663051538157992024288745841) (16040044891841843032974859388621720245138156640625) := rfl
  have hBridge3 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt4 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge8 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge10 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge9.trans hBridge8
  have hInt11 : (16040044891841843032974859388621720245138156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64240419625276921205065026665496745961132988268730149258611087482666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1529918263992443758663051538157992024288745841 : Int) * (39114169606326091077529 : Int) * (64240419625276921205065026665496745961132988268730149258611087482666015625 : Int) = (59841482461616420573999322735807246166942476820944413717119707306889 : Int) * 16040044891841843032974859388621720245138156640625 * 4005002483375240434505625 := rfl
  have hBridge15 : (q11EdgeS001G007082P07LogP2 * (q11EdgeS001G007082P07LogY ^ 2)) = N3.frac (59841482461616420573999322735807246166942476820944413717119707306889) (64240419625276921205065026665496745961132988268730149258611087482666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64240419625276921205065026665496745961132988268730149258611087482666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64240419625276921205065026665496745961132988268730149258611087482666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59841482461616420573999322735807246166942476820944413717119707306889 : Int) * 64240419625276921205065026665496745961132988268730149258611087482666015625 = (59841482461616420573999322735807246166942476820944413717119707306889 : Int) * 64240419625276921205065026665496745961132988268730149258611087482666015625 := rfl
  have hBridge19 : (q11EdgeS001G007082P07LogP2 * (q11EdgeS001G007082P07LogY ^ 2)) = q11EdgeS001G007082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P07LogY ^ 2) 2 q11EdgeS001G007082P07LogP2 q11EdgeS001G007082P07LogP3 q11EdgeS001G007082P07LogP2_exact hBridge19
theorem q11EdgeS001G007082P07LogP4_exact : (q11EdgeS001G007082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P07LogP4 := by
  have hBridge1 : q11EdgeS001G007082P07LogP4 = N3.frac (2340649894497652832742878637185552039729417041914367918515555007671162571765718528694797281) (257283040132301601961893375427978724891251415397259200863971091529470296460934591163598785400390625) := rfl
  have hBridge2 : q11EdgeS001G007082P07LogP3 = N3.frac (59841482461616420573999322735807246166942476820944413717119707306889) (64240419625276921205065026665496745961132988268730149258611087482666015625) := rfl
  have hBridge3 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt4 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge8 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge10 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge9.trans hBridge8
  have hInt11 : (64240419625276921205065026665496745961132988268730149258611087482666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257283040132301601961893375427978724891251415397259200863971091529470296460934591163598785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59841482461616420573999322735807246166942476820944413717119707306889 : Int) * (39114169606326091077529 : Int) * (257283040132301601961893375427978724891251415397259200863971091529470296460934591163598785400390625 : Int) = (2340649894497652832742878637185552039729417041914367918515555007671162571765718528694797281 : Int) * 64240419625276921205065026665496745961132988268730149258611087482666015625 * 4005002483375240434505625 := rfl
  have hBridge15 : (q11EdgeS001G007082P07LogP3 * (q11EdgeS001G007082P07LogY ^ 2)) = N3.frac (2340649894497652832742878637185552039729417041914367918515555007671162571765718528694797281) (257283040132301601961893375427978724891251415397259200863971091529470296460934591163598785400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257283040132301601961893375427978724891251415397259200863971091529470296460934591163598785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257283040132301601961893375427978724891251415397259200863971091529470296460934591163598785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2340649894497652832742878637185552039729417041914367918515555007671162571765718528694797281 : Int) * 257283040132301601961893375427978724891251415397259200863971091529470296460934591163598785400390625 = (2340649894497652832742878637185552039729417041914367918515555007671162571765718528694797281 : Int) * 257283040132301601961893375427978724891251415397259200863971091529470296460934591163598785400390625 := rfl
  have hBridge19 : (q11EdgeS001G007082P07LogP3 * (q11EdgeS001G007082P07LogY ^ 2)) = q11EdgeS001G007082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P07LogY ^ 2) 3 q11EdgeS001G007082P07LogP3 q11EdgeS001G007082P07LogP4 q11EdgeS001G007082P07LogP3_exact hBridge19
theorem q11EdgeS001G007082P07LogP5_exact : (q11EdgeS001G007082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P07LogP5 := by
  have hBridge1 : q11EdgeS001G007082P07LogP5 = N3.frac (91552576962410464115026184983940305482116780237491467113899478310768170109842422691752296605986648237337509398649) (1030419214660199564132433647676277100009937834065019057544720788668677675786606691099501173426250028187531952762603759765625) := rfl
  have hBridge2 : q11EdgeS001G007082P07LogP4 = N3.frac (2340649894497652832742878637185552039729417041914367918515555007671162571765718528694797281) (257283040132301601961893375427978724891251415397259200863971091529470296460934591163598785400390625) := rfl
  have hBridge3 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt4 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge8 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge10 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge9.trans hBridge8
  have hInt11 : (257283040132301601961893375427978724891251415397259200863971091529470296460934591163598785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1030419214660199564132433647676277100009937834065019057544720788668677675786606691099501173426250028187531952762603759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2340649894497652832742878637185552039729417041914367918515555007671162571765718528694797281 : Int) * (39114169606326091077529 : Int) * (1030419214660199564132433647676277100009937834065019057544720788668677675786606691099501173426250028187531952762603759765625 : Int) = (91552576962410464115026184983940305482116780237491467113899478310768170109842422691752296605986648237337509398649 : Int) * 257283040132301601961893375427978724891251415397259200863971091529470296460934591163598785400390625 * 4005002483375240434505625 := rfl
  have hBridge15 : (q11EdgeS001G007082P07LogP4 * (q11EdgeS001G007082P07LogY ^ 2)) = N3.frac (91552576962410464115026184983940305482116780237491467113899478310768170109842422691752296605986648237337509398649) (1030419214660199564132433647676277100009937834065019057544720788668677675786606691099501173426250028187531952762603759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1030419214660199564132433647676277100009937834065019057544720788668677675786606691099501173426250028187531952762603759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1030419214660199564132433647676277100009937834065019057544720788668677675786606691099501173426250028187531952762603759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91552576962410464115026184983940305482116780237491467113899478310768170109842422691752296605986648237337509398649 : Int) * 1030419214660199564132433647676277100009937834065019057544720788668677675786606691099501173426250028187531952762603759765625 = (91552576962410464115026184983940305482116780237491467113899478310768170109842422691752296605986648237337509398649 : Int) * 1030419214660199564132433647676277100009937834065019057544720788668677675786606691099501173426250028187531952762603759765625 := rfl
  have hBridge19 : (q11EdgeS001G007082P07LogP4 * (q11EdgeS001G007082P07LogY ^ 2)) = q11EdgeS001G007082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P07LogY ^ 2) 4 q11EdgeS001G007082P07LogP4 q11EdgeS001G007082P07LogP5 q11EdgeS001G007082P07LogP4_exact hBridge19
theorem q11EdgeS001G007082P07LogP6_exact : (q11EdgeS001G007082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P07LogP6 := by
  have hBridge1 : q11EdgeS001G007082P07LogP6 = N3.frac (3581003023203945658456540022565425370868430515882747091378291199717419130477985528413976472690529301148086880160276530232148617226858321) (4126831513631664209457952662160465605780551423724351394769029194880249619971935118036793935608628745957046068839316161252291400446951389312744140625) := rfl
  have hBridge2 : q11EdgeS001G007082P07LogP5 = N3.frac (91552576962410464115026184983940305482116780237491467113899478310768170109842422691752296605986648237337509398649) (1030419214660199564132433647676277100009937834065019057544720788668677675786606691099501173426250028187531952762603759765625) := rfl
  have hBridge3 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hInt4 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge8 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge10 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge9.trans hBridge8
  have hInt11 : (1030419214660199564132433647676277100009937834065019057544720788668677675786606691099501173426250028187531952762603759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4126831513631664209457952662160465605780551423724351394769029194880249619971935118036793935608628745957046068839316161252291400446951389312744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91552576962410464115026184983940305482116780237491467113899478310768170109842422691752296605986648237337509398649 : Int) * (39114169606326091077529 : Int) * (4126831513631664209457952662160465605780551423724351394769029194880249619971935118036793935608628745957046068839316161252291400446951389312744140625 : Int) = (3581003023203945658456540022565425370868430515882747091378291199717419130477985528413976472690529301148086880160276530232148617226858321 : Int) * 1030419214660199564132433647676277100009937834065019057544720788668677675786606691099501173426250028187531952762603759765625 * 4005002483375240434505625 := rfl
  have hBridge15 : (q11EdgeS001G007082P07LogP5 * (q11EdgeS001G007082P07LogY ^ 2)) = N3.frac (3581003023203945658456540022565425370868430515882747091378291199717419130477985528413976472690529301148086880160276530232148617226858321) (4126831513631664209457952662160465605780551423724351394769029194880249619971935118036793935608628745957046068839316161252291400446951389312744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4126831513631664209457952662160465605780551423724351394769029194880249619971935118036793935608628745957046068839316161252291400446951389312744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4126831513631664209457952662160465605780551423724351394769029194880249619971935118036793935608628745957046068839316161252291400446951389312744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3581003023203945658456540022565425370868430515882747091378291199717419130477985528413976472690529301148086880160276530232148617226858321 : Int) * 4126831513631664209457952662160465605780551423724351394769029194880249619971935118036793935608628745957046068839316161252291400446951389312744140625 = (3581003023203945658456540022565425370868430515882747091378291199717419130477985528413976472690529301148086880160276530232148617226858321 : Int) * 4126831513631664209457952662160465605780551423724351394769029194880249619971935118036793935608628745957046068839316161252291400446951389312744140625 := rfl
  have hBridge19 : (q11EdgeS001G007082P07LogP5 * (q11EdgeS001G007082P07LogY ^ 2)) = q11EdgeS001G007082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P07LogY ^ 2) 5 q11EdgeS001G007082P07LogP5 q11EdgeS001G007082P07LogP6 q11EdgeS001G007082P07LogP5_exact hBridge19
def q11EdgeS001G007082P07LogPositive : QI := ⟨((544093851577 : Rat) / 1099511627776), ((544093851579 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082P07LogPositive_exact : logPos q11EdgeS001G007082P07LogArgument q11EdgeS001G007082P07LogK = q11EdgeS001G007082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082P07LogArgument q11EdgeS001G007082P07LogK q11EdgeS001G007082P07LogDown q11EdgeS001G007082P07LogUp q11EdgeS001G007082P07LogY q11EdgeS001G007082P07LogH0 q11EdgeS001G007082P07LogP6 q11EdgeS001G007082P07LogPositive
    q11EdgeS001G007082P07LogDown_exact q11EdgeS001G007082P07LogUp_exact q11EdgeS001G007082P07LogY_exact q11EdgeS001G007082P07LogH0_exact q11EdgeS001G007082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P07LogDown = N3.frac (901738602299) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082P07LogUp = N3.frac (225434650575) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G007082P07LogY = N3.frac (-197773025477) (2001250230075) := rfl
  have hBridge7 : q11EdgeS001G007082P07LogH0 = N3.frac (79602097973404807834358722170012911520697680244198625148904796921533856187435296193175598679694509767433977932954269987188668) (79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125) := rfl
  have hBridge8 : q11EdgeS001G007082P07LogP6 = N3.frac (3581003023203945658456540022565425370868430515882747091378291199717419130477985528413976472690529301148086880160276530232148617226858321) (4126831513631664209457952662160465605780551423724351394769029194880249619971935118036793935608628745957046068839316161252291400446951389312744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (901738602299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901738602298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001250230075 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001250230074 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197773025477 : Int) * 1 < (0 : Int) * 2001250230075 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197773025476 rfl
  have hBridge16 : q11EdgeS001G007082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G007082P07LogY) = N3.frac (197773025477) (2001250230075) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197773025477) (2001250230075))
  have hInt18 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197773025477 : Int) * (79602097973404807834358722170012911520697680244198625148904796921533856187435296193175598679694509767433977932954269987188668 : Int) * (158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375 : Int) = (-15743147750516839128258916755687128275601889127750694273022721320210026509675694921301958791213949842811745462649620636052200899969694636 : Int) * 2001250230075 * 79342279528835366438197390871073336700765213223006467430943500727488181035568715214661590353821252170439960362720489501953125 := rfl
  have hBridge22 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogH0) = N3.frac (-15743147750516839128258916755687128275601889127750694273022721320210026509675694921301958791213949842811745462649620636052200899969694636) (158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15743147750516839128258916755687128275601889127750694273022721320210026509675694921301958791213949842811745462649620636052200899969694636 : Int) * (158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375 : Int) = (-31486295501033678256517833511374256551203778255501388546045442640420053019351389842603917582427899685623490925299241272104401799939389272 : Int) * 1 * 158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogH0)) = N3.frac (-31486295501033678256517833511374256551203778255501388546045442640420053019351389842603917582427899685623490925299241272104401799939389272) (158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4126831513631664209457952662160465605780551423724351394769029194880249619971935118036793935608628745957046068839316161252291400446951389312744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8258822516136128497982870756187090540137452786688727042161666827738491564042266470014106145952133013001797171332055755911813965265405425694470107555389404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197773025477 : Int) * (3581003023203945658456540022565425370868430515882747091378291199717419130477985528413976472690529301148086880160276530232148617226858321 : Int) * (8258822516136128497982870756187090540137452786688727042161666827738491564042266470014106145952133013001797171332055755911813965265405425694470107555389404296875 : Int) = (708225802141327966876848830380102026772104282032682793647906432486438028892709819098654676336302646212575591899747816056967889199257771807802444117 : Int) * 2001250230075 * 4126831513631664209457952662160465605780551423724351394769029194880249619971935118036793935608628745957046068839316161252291400446951389312744140625 := rfl
  have hBridge32 : ((-q11EdgeS001G007082P07LogY) * q11EdgeS001G007082P07LogP6) = N3.frac (708225802141327966876848830380102026772104282032682793647906432486438028892709819098654676336302646212575591899747816056967889199257771807802444117) (8258822516136128497982870756187090540137452786688727042161666827738491564042266470014106145952133013001797171332055755911813965265405425694470107555389404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001250230075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197773025477 : Int) * (-197773025477 : Int) * (4005002483375240434505625 : Int) = (39114169606326091077529 : Int) * 2001250230075 * 2001250230075 := rfl
  have hBridge37 : (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) = N3.frac (39114169606326091077529) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G007082P07LogY ^ 2) = (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogY) := pow_two q11EdgeS001G007082P07LogY
  have hBridge39 : (q11EdgeS001G007082P07LogY ^ 2) = N3.frac (39114169606326091077529) (4005002483375240434505625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4005002483375240434505625 - (39114169606326091077529 : Int) * 1) * (4005002483375240434505625 : Int) = (3965888313768914343428096 : Int) * 1 * 4005002483375240434505625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G007082P07LogY ^ 2)) = N3.frac (3965888313768914343428096) (4005002483375240434505625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8258822516136128497982870756187090540137452786688727042161666827738491564042266470014106145952133013001797171332055755911813965265405425694470107555389404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4005002483375240434505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8178164143017605003870917654185976548920587990427348215650496794825230724686390162560077668079980111011339601481707005017009310580374241280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3965888313768914343428096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (708225802141327966876848830380102026772104282032682793647906432486438028892709819098654676336302646212575591899747816056967889199257771807802444117 : Int) * 4005002483375240434505625 * (8178164143017605003870917654185976548920587990427348215650496794825230724686390162560077668079980111011339601481707005017009310580374241280000000000000000000000 : Int) = (708225802141327966876848830380102026772104282032682793647906432486438028892709819098654676336302646212575591899747816056967889199257771807802444117 : Int) * 8258822516136128497982870756187090540137452786688727042161666827738491564042266470014106145952133013001797171332055755911813965265405425694470107555389404296875 * (3965888313768914343428096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G007082P07LogY) * q11EdgeS001G007082P07LogP6) / ((1 : Rat) - (q11EdgeS001G007082P07LogY ^ 2))) = N3.frac (708225802141327966876848830380102026772104282032682793647906432486438028892709819098654676336302646212575591899747816056967889199257771807802444117) (8178164143017605003870917654185976548920587990427348215650496794825230724686390162560077668079980111011339601481707005017009310580374241280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8178164143017605003870917654185976548920587990427348215650496794825230724686390162560077668079980111011339601481707005017009310580374241280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4089082071508802501935458827092988274460293995213674107825248397412615362343195081280038834039990055505669800740853502508504655290187120640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (708225802141327966876848830380102026772104282032682793647906432486438028892709819098654676336302646212575591899747816056967889199257771807802444117 : Int) * (4089082071508802501935458827092988274460293995213674107825248397412615362343195081280038834039990055505669800740853502508504655290187120640000000000000000000000 : Int) = (708225802141327966876848830380102026772104282032682793647906432486438028892709819098654676336302646212575591899747816056967889199257771807802444117 : Int) * 1 * 8178164143017605003870917654185976548920587990427348215650496794825230724686390162560077668079980111011339601481707005017009310580374241280000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G007082P07LogY) * q11EdgeS001G007082P07LogP6) / ((1 : Rat) - (q11EdgeS001G007082P07LogY ^ 2)))) = N3.frac (708225802141327966876848830380102026772104282032682793647906432486438028892709819098654676336302646212575591899747816056967889199257771807802444117) (4089082071508802501935458827092988274460293995213674107825248397412615362343195081280038834039990055505669800740853502508504655290187120640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G007082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G007082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G007082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G007082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((225434650575 : Int) * 1099511627776 - (901738602299 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G007082P07LogUp - q11EdgeS001G007082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901738602299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901738602299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (901738602299 : Int) = (1 : Int) * 1099511627776 * (901738602299 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G007082P07LogUp - q11EdgeS001G007082P07LogDown) / q11EdgeS001G007082P07LogDown) = N3.frac (1) (901738602299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4089082071508802501935458827092988274460293995213674107825248397412615362343195081280038834039990055505669800740853502508504655290187120640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (62971863901235558529806065937232019426688527526290581260508825320154276580085204251712598044215846854787314931409143938630971691468881657856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31486295501033678256517833511374256551203778255501388546045442640420053019351389842603917582427899685623490925299241272104401799939389272 : Int) * 4089082071508802501935458827092988274460293995213674107825248397412615362343195081280038834039990055505669800740853502508504655290187120640000000000000000000000 - (708225802141327966876848830380102026772104282032682793647906432486438028892709819098654676336302646212575591899747816056967889199257771807802444117 : Int) * 158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375) * (62971863901235558529806065937232019426688527526290581260508825320154276580085204251712598044215846854787314931409143938630971691468881657856000000000000000000000 : Int) = (-12487113137153327502261638020203226029444526393512696159845738545031290647789959139753226676464213163168443091943070084396826333020410540615028276770638266218013 : Int) * 158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375 * 4089082071508802501935458827092988274460293995213674107825248397412615362343195081280038834039990055505669800740853502508504655290187120640000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P07LogY) * q11EdgeS001G007082P07LogP6) / ((1 : Rat) - (q11EdgeS001G007082P07LogY ^ 2))))) = N3.frac (-12487113137153327502261638020203226029444526393512696159845738545031290647789959139753226676464213163168443091943070084396826333020410540615028276770638266218013) (62971863901235558529806065937232019426688527526290581260508825320154276580085204251712598044215846854787314931409143938630971691468881657856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G007082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (62971863901235558529806065937232019426688527526290581260508825320154276580085204251712598044215846854787314931409143938630971691468881657856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (62971863901235558529806065937232019426688527526290581260508825320154276580085204251712598044215846854787314931409143938630971691468881657856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12487113137153327502261638020203226029444526393512696159845738545031290647789959139753226676464213163168443091943070084396826333020410540615028276770638266218013 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 62971863901235558529806065937232019426688527526290581260508825320154276580085204251712598044215846854787314931409143938630971691468881657856000000000000000000000) * (62971863901235558529806065937232019426688527526290581260508825320154276580085204251712598044215846854787314931409143938630971691468881657856000000000000000000000 : Int) = (31161656780592698225140940080658276450096730418084858594829700216914639405389134832856977103306371059564645166773640789873841990120884341440493768444495582611939 : Int) * 62971863901235558529806065937232019426688527526290581260508825320154276580085204251712598044215846854787314931409143938630971691468881657856000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P07LogY) * q11EdgeS001G007082P07LogP6) / ((1 : Rat) - (q11EdgeS001G007082P07LogY ^ 2))))) + ((q11EdgeS001G007082P07LogK : Rat) * L2.lo)) = N3.frac (31161656780592698225140940080658276450096730418084858594829700216914639405389134832856977103306371059564645166773640789873841990120884341440493768444495582611939) (62971863901235558529806065937232019426688527526290581260508825320154276580085204251712598044215846854787314931409143938630971691468881657856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4089082071508802501935458827092988274460293995213674107825248397412615362343195081280038834039990055505669800740853502508504655290187120640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31486295501033678256517833511374256551203778255501388546045442640420053019351389842603917582427899685623490925299241272104401799939389272 : Int) * 4089082071508802501935458827092988274460293995213674107825248397412615362343195081280038834039990055505669800740853502508504655290187120640000000000000000000000 + (708225802141327966876848830380102026772104282032682793647906432486438028892709819098654676336302646212575591899747816056967889199257771807802444117 : Int) * 158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375) * (104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 : Int) = (-20811855228552523579259475198039031809114698751813525579931886524978225216115628080772218690059957665228808284066204593610523500476426549379485228998263251565349 : Int) * 158783755161756739681239461749000219734604324391098125229388675005211652174275143081813660708850181561517563789868260068700313568115234375 * 4089082071508802501935458827092988274460293995213674107825248397412615362343195081280038834039990055505669800740853502508504655290187120640000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P07LogY) * q11EdgeS001G007082P07LogP6) / ((1 : Rat) - (q11EdgeS001G007082P07LogY ^ 2))))) = N3.frac (-20811855228552523579259475198039031809114698751813525579931886524978225216115628080772218690059957665228808284066204593610523500476426549379485228998263251565349) (104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901738602299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20811855228552523579259475198039031809114698751813525579931886524978225216115628080772218690059957665228808284066204593610523500476426549379485228998263251565349 : Int) * 901738602299 + (1 : Int) * 104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000) * (104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 : Int) = (-20811855228436133855857949201351926281143439205452874593647523165168153859150054674795192295258104169743274125974193048248248856313270827139485228998263251565349 : Int) * 104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 * 901738602299 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P07LogY) * q11EdgeS001G007082P07LogP6) / ((1 : Rat) - (q11EdgeS001G007082P07LogY ^ 2))))) + ((q11EdgeS001G007082P07LogUp - q11EdgeS001G007082P07LogDown) / q11EdgeS001G007082P07LogDown)) = N3.frac (-20811855228436133855857949201351926281143439205452874593647523165168153859150054674795192295258104169743274125974193048248248856313270827139485228998263251565349) (104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G007082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20811855228436133855857949201351926281143439205452874593647523165168153859150054674795192295258104169743274125974193048248248856313270827139485228998263251565349 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000) * (104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 : Int) = (51936094634473909023251300739919303782308332257105103363189355650618880531582616655088737798659678208564727301960684820294177207141235882850769799179407965914331 : Int) * 104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P07LogY) * q11EdgeS001G007082P07LogP6) / ((1 : Rat) - (q11EdgeS001G007082P07LogY ^ 2))))) + ((q11EdgeS001G007082P07LogUp - q11EdgeS001G007082P07LogDown) / q11EdgeS001G007082P07LogDown)) + ((q11EdgeS001G007082P07LogK : Rat) * L2.hi)) = N3.frac (51936094634473909023251300739919303782308332257105103363189355650618880531582616655088737798659678208564727301960684820294177207141235882850769799179407965914331) (104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (62971863901235558529806065937232019426688527526290581260508825320154276580085204251712598044215846854787314931409143938630971691468881657856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544093851577 : Int) * 62971863901235558529806065937232019426688527526290581260508825320154276580085204251712598044215846854787314931409143938630971691468881657856000000000000000000000 ≤ (31161656780592698225140940080658276450096730418084858594829700216914639405389134832856977103306371059564645166773640789873841990120884341440493768444495582611939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20601141953663184456868497095814566145709416371641367767274992756794110633872915124511893373369259026654077397989276167474519406186915944679761544894531621617664 rfl
  have hInt115 : (31161656780592698225140940080658276450096730418084858594829700216914639405389134832856977103306371059564645166773640789873841990120884341440493768444495582611939 : Int) * 1099511627776 < ((544093851577 : Int)+1) * 62971863901235558529806065937232019426688527526290581260508825320154276580085204251712598044215846854787314931409143938630971691468881657856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42370721947572374072937568841417453280979111154649213493233832563360165946212289127200704670846587828133237533419867771156452285281965713176238455105468378382335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P07LogY) * q11EdgeS001G007082P07LogP6) / ((1 : Rat) - (q11EdgeS001G007082P07LogY ^ 2))))) + ((q11EdgeS001G007082P07LogK : Rat) * L2.lo))) = N3.frac (544093851577) 1099511627776 := root129_rdn_cert (544093851577 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544093851579 : Int)-1) * 104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 < (51936094634473909023251300739919303782308332257105103363189355650618880531582616655088737798659678208564727301960684820294177207141235882850769799179407965914331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97327379669716026497320521080667370862621984952665622823300052367878094653478329758978304814979858690891222221481066845142287827048609029131481662447201976057855 rfl
  have hInt119 : (51936094634473909023251300739919303782308332257105103363189355650618880531582616655088737798659678208564727301960684820294177207141235882850769799179407965914331 : Int) * 1099511627776 ≤ (544093851579 : Int) * 104953106502059264216343443228720032377814212543817635434181375533590460966808673752854330073693078091312191552348573231051619485781469429760000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7625726832343237719022922148052661515192227591152012610881323165712366313330343993876025258713219400420969330867506385909331658732860400628518337552798023942144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P07LogY) * q11EdgeS001G007082P07LogP6) / ((1 : Rat) - (q11EdgeS001G007082P07LogY ^ 2))))) + ((q11EdgeS001G007082P07LogUp - q11EdgeS001G007082P07LogDown) / q11EdgeS001G007082P07LogDown)) + ((q11EdgeS001G007082P07LogK : Rat) * L2.hi))) = N3.frac (544093851579) 1099511627776 := root129_rup_cert (544093851579 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G007082P07LogPositive.lo = N3.frac (544093851577) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G007082P07LogPositive.hi = N3.frac (544093851579) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544093851577 : Int) * 1099511627776 = (544093851577 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P07LogY) * q11EdgeS001G007082P07LogP6) / ((1 : Rat) - (q11EdgeS001G007082P07LogY ^ 2))))) + ((q11EdgeS001G007082P07LogK : Rat) * L2.lo))) = q11EdgeS001G007082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544093851579 : Int) * 1099511627776 = (544093851579 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G007082P07LogY * q11EdgeS001G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P07LogY) * q11EdgeS001G007082P07LogP6) / ((1 : Rat) - (q11EdgeS001G007082P07LogY ^ 2))))) + ((q11EdgeS001G007082P07LogUp - q11EdgeS001G007082P07LogDown) / q11EdgeS001G007082P07LogDown)) + ((q11EdgeS001G007082P07LogK : Rat) * L2.hi))) = q11EdgeS001G007082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G007082P07LogValue : QI := ⟨((544093851577 : Rat) / 1099511627776), ((544093851579 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082P07LogValue_exact : logI q11EdgeS001G007082P07LogArgument = q11EdgeS001G007082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082P07LogArgument q11EdgeS001G007082P07LogK q11EdgeS001G007082P07LogPositive q11EdgeS001G007082P07LogValue q11EdgeS001G007082P07LogK_exact q11EdgeS001G007082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P07LogArgument = N3.frac (642427307851318783924216500782735671383929) (391663555925321920758115628750448469140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391663555925321920758115628750448469140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391663555925321920758115628750448469140624 rfl
  have hInt7 : (0 : Int) * 391663555925321920758115628750448469140625 < (642427307851318783924216500782735671383929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642427307851318783924216500782735671383928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P07LogPositive.lo = N3.frac (544093851577) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G007082P07LogPositive.hi = N3.frac (544093851579) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G007082P07LogValue.lo = N3.frac (544093851577) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G007082P07LogValue.hi = N3.frac (544093851579) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544093851577 : Int) * 1099511627776 = (544093851577 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G007082P07LogPositive.lo = q11EdgeS001G007082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544093851579 : Int) * 1099511627776 = (544093851579 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G007082P07LogPositive.hi = q11EdgeS001G007082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082P07AtanMagnitude : Rat := ((799816210072111542923 : Rat) / 52166444743750000000)
def q11EdgeS001G007082P07AtanReduced : Rat := ((52166444743750000000 : Rat) / 799816210072111542923)
def q11EdgeS001G007082P07AtanRatio : Rat := ((52166444743750000000 : Rat) / 799816210072111542923)
def q11EdgeS001G007082P07AtanDown : Rat := ((71713490991 : Rat) / 1099511627776)
def q11EdgeS001G007082P07AtanUp : Rat := ((4482093187 : Rat) / 68719476736)
def q11EdgeS001G007082P07AtanIndex : Nat := 0
theorem q11EdgeS001G007082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082P07AtanArgument = q11EdgeS001G007082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082P07AtanArgument = N3.frac (799816210072111542923) (52166444743750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (52166444743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52166444743749999999 rfl
  have hInt5 : (0 : Int) * 52166444743750000000 ≤ (799816210072111542923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799816210072111542923 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082P07AtanMagnitude = N3.frac (799816210072111542923) (52166444743750000000) := rfl
  have hInt8 : (52166444743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52166444743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799816210072111542923 : Int) * 52166444743750000000 = (799816210072111542923 : Int) * 52166444743750000000 := rfl
  have hBridge11 : q11EdgeS001G007082P07AtanArgument = q11EdgeS001G007082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082P07AtanMagnitude = q11EdgeS001G007082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G007082P07AtanMagnitude = N3.frac (799816210072111542923) (52166444743750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (52166444743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52166444743749999999 rfl
  have hInt5 : (1 : Int) * 52166444743750000000 < (799816210072111542923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 747649765328361542922 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (52166444743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (799816210072111542923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799816210072111542923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 52166444743750000000 * (799816210072111542923 : Int) = (52166444743750000000 : Int) * 1 * (799816210072111542923 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082P07AtanMagnitude) = N3.frac (52166444743750000000) (799816210072111542923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082P07AtanReduced = N3.frac (52166444743750000000) (799816210072111542923) := rfl
  have hInt14 : (799816210072111542923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (799816210072111542923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (52166444743750000000 : Int) * 799816210072111542923 = (52166444743750000000 : Int) * 799816210072111542923 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082P07AtanMagnitude) = q11EdgeS001G007082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082P07AtanIndex_exact : atIdx q11EdgeS001G007082P07AtanReduced = q11EdgeS001G007082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G007082P07AtanReduced = N3.frac (52166444743750000000) (799816210072111542923) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (799816210072111542923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799816210072111542922 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (52166444743750000000 : Int) * 8 < (1 : Int) * 799816210072111542923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382484652122111542922 rfl
  have hBridge13 : q11EdgeS001G007082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082P07AtanIndex]
theorem q11EdgeS001G007082P07AtanRatio_exact : (q11EdgeS001G007082P07AtanReduced - (q11EdgeS001G007082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082P07AtanReduced * ((q11EdgeS001G007082P07AtanIndex : Rat) / 4)) = q11EdgeS001G007082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G007082P07AtanReduced = N3.frac (52166444743750000000) (799816210072111542923) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (799816210072111542923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799816210072111542923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((52166444743750000000 : Int) * 1 - (0 : Int) * 799816210072111542923) * (799816210072111542923 : Int) = (52166444743750000000 : Int) * 799816210072111542923 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082P07AtanReduced - ((q11EdgeS001G007082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (52166444743750000000) (799816210072111542923) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (799816210072111542923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52166444743750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 799816210072111542923 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082P07AtanReduced * ((q11EdgeS001G007082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082P07AtanReduced * ((q11EdgeS001G007082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (799816210072111542923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (799816210072111542923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (52166444743750000000 : Int) * 1 * (799816210072111542923 : Int) = (52166444743750000000 : Int) * 799816210072111542923 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P07AtanReduced - ((q11EdgeS001G007082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P07AtanReduced * ((q11EdgeS001G007082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (52166444743750000000) (799816210072111542923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082P07AtanRatio = N3.frac (52166444743750000000) (799816210072111542923) := rfl
  have hInt35 : (799816210072111542923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (799816210072111542923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (52166444743750000000 : Int) * 799816210072111542923 = (52166444743750000000 : Int) * 799816210072111542923 := rfl
  have hBridge38 : ((q11EdgeS001G007082P07AtanReduced - ((q11EdgeS001G007082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P07AtanReduced * ((q11EdgeS001G007082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082P07AtanDown_exact : rdn q11EdgeS001G007082P07AtanRatio = q11EdgeS001G007082P07AtanDown := by
  have hBridge1 : q11EdgeS001G007082P07AtanRatio = N3.frac (52166444743750000000) (799816210072111542923) := rfl
  have hInt2 : 0 < (799816210072111542923 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71713490991 : Int) * 799816210072111542923 ≤ (52166444743750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25187108644329693307 rfl
  have hInt4 : (52166444743750000000 : Int) * 1099511627776 < ((71713490991 : Int)+1) * 799816210072111542923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 774629101427781849615 rfl
  have hBridge5 : (rdn q11EdgeS001G007082P07AtanRatio) = N3.frac (71713490991) 1099511627776 := root129_rdn_cert (71713490991 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71713490991 : Int) * 1099511627776 = (71713490991 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082P07AtanRatio) = q11EdgeS001G007082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082P07AtanUp_exact : rup q11EdgeS001G007082P07AtanRatio = q11EdgeS001G007082P07AtanUp := by
  have hBridge1 : q11EdgeS001G007082P07AtanRatio = N3.frac (52166444743750000000) (799816210072111542923) := rfl
  have hInt2 : 0 < (799816210072111542923 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71713490992 : Int)-1) * 799816210072111542923 < (52166444743750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25187108644329693306 rfl
  have hInt4 : (52166444743750000000 : Int) * 1099511627776 ≤ (71713490992 : Int) * 799816210072111542923 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 774629101427781849616 rfl
  have hBridge5 : (rup q11EdgeS001G007082P07AtanRatio) = N3.frac (71713490992) 1099511627776 := root129_rup_cert (71713490992 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P07AtanUp = N3.frac (4482093187) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71713490992 : Int) * 68719476736 = (4482093187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082P07AtanRatio) = q11EdgeS001G007082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082P07AtanH0 : Rat := ((992760047855559591957803386864053005378737638333510547800741153378264680118586644248891449540736045571573404582839915008637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G007082P07AtanH1 : Rat := ((820262364723745408693337969173673309082644228578166651468320491284471583133375441088542014278729449 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G007082P07AtanH2 : Rat := ((135635193446393564054399673566288158219597019458679211525663009016522441277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G007082P07AtanH3 : Rat := ((16023510749730076117023039349668863335456946410695 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G007082P07AtanH4 : Rat := ((13251898592649874778309207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G007082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P07AtanP1 : Rat := ((5142824790116238162081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G007082P07AtanP2 : Rat := ((26448646821834129103001920886303968826250561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G007082P07AtanP3 : Rat := ((136020756540357614515078223180075038778665127763666474037035177441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G007082P07AtanP4 : Rat := ((699530918706116578138526444173348724215529395778798041375371525317566235742085552814721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G007082P07AtanP5 : Rat := ((3597564950174603250990018264780996014298824186650823199072462299820048039162837086423043031534636025360794401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G007082P07AtanP6 : Rat := ((18501646209811238765381378196606937490001951283638122341472605505420815396467774175897214222616517375285322756037230436086355308481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G007082P07AtanH6_exact : hsum (-q11EdgeS001G007082P07AtanDown ^ 2) 6 0 = q11EdgeS001G007082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge8 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (-5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082P07AtanH5_exact : hsum (-q11EdgeS001G007082P07AtanDown ^ 2) 5 1 = q11EdgeS001G007082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge8 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (-5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5142824790116238162081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH6)) = q11EdgeS001G007082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P07AtanDown ^ 2) 5 0 q11EdgeS001G007082P07AtanH6 q11EdgeS001G007082P07AtanH5 q11EdgeS001G007082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_679e76a857271b8f : q11EdgeS001G007082P07AtanH4 = N3.frac (13251898592649874778309207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanH4_exact : hsum (-q11EdgeS001G007082P07AtanDown ^ 2) 4 2 = q11EdgeS001G007082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge8 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (-5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P07AtanH4 = N3.frac (13251898592649874778309207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_679e76a857271b8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5142824790116238162081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5142824790116238162081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH5) = N3.frac (-5142824790116238162081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5142824790116238162081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251898592649874778309207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH5)) = N3.frac (13251898592649874778309207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251898592649874778309207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251898592649874778309207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH5)) = q11EdgeS001G007082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P07AtanDown ^ 2) 4 1 q11EdgeS001G007082P07AtanH5 q11EdgeS001G007082P07AtanH4 q11EdgeS001G007082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2523fd2cfc4a3ad2 : q11EdgeS001G007082P07AtanH3 = N3.frac (16023510749730076117023039349668863335456946410695) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanH3_exact : hsum (-q11EdgeS001G007082P07AtanDown ^ 2) 3 3 = q11EdgeS001G007082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge8 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (-5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P07AtanH3 = N3.frac (16023510749730076117023039349668863335456946410695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2523fd2cfc4a3ad2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P07AtanH4 = N3.frac (13251898592649874778309207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_679e76a857271b8f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5142824790116238162081 : Int) * (13251898592649874778309207 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7572465844265140459641972887178554394044508863 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH4) = N3.frac (-7572465844265140459641972887178554394044508863) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7572465844265140459641972887178554394044508863 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16023510749730076117023039349668863335456946410695 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH4)) = N3.frac (16023510749730076117023039349668863335456946410695) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16023510749730076117023039349668863335456946410695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16023510749730076117023039349668863335456946410695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH4)) = q11EdgeS001G007082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P07AtanDown ^ 2) 3 2 q11EdgeS001G007082P07AtanH4 q11EdgeS001G007082P07AtanH3 q11EdgeS001G007082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d06c4617d6c57c39 : q11EdgeS001G007082P07AtanH2 = N3.frac (135635193446393564054399673566288158219597019458679211525663009016522441277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanH2_exact : hsum (-q11EdgeS001G007082P07AtanDown ^ 2) 2 4 = q11EdgeS001G007082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge8 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (-5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P07AtanH2 = N3.frac (135635193446393564054399673566288158219597019458679211525663009016522441277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d06c4617d6c57c39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P07AtanH3 = N3.frac (16023510749730076117023039349668863335456946410695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2523fd2cfc4a3ad2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5142824790116238162081 : Int) * (16023510749730076117023039349668863335456946410695 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-82406108308405864702846798183313499823848120148689649940133696601856295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH3) = N3.frac (-82406108308405864702846798183313499823848120148689649940133696601856295) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-82406108308405864702846798183313499823848120148689649940133696601856295 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135635193446393564054399673566288158219597019458679211525663009016522441277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH3)) = N3.frac (135635193446393564054399673566288158219597019458679211525663009016522441277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135635193446393564054399673566288158219597019458679211525663009016522441277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135635193446393564054399673566288158219597019458679211525663009016522441277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH3)) = q11EdgeS001G007082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P07AtanDown ^ 2) 2 3 q11EdgeS001G007082P07AtanH3 q11EdgeS001G007082P07AtanH2 q11EdgeS001G007082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a17eff3172357ee9 : q11EdgeS001G007082P07AtanH1 = N3.frac (820262364723745408693337969173673309082644228578166651468320491284471583133375441088542014278729449) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanH1_exact : hsum (-q11EdgeS001G007082P07AtanDown ^ 2) 1 5 = q11EdgeS001G007082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge8 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (-5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P07AtanH1 = N3.frac (820262364723745408693337969173673309082644228578166651468320491284471583133375441088542014278729449) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a17eff3172357ee9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P07AtanH2 = N3.frac (135635193446393564054399673566288158219597019458679211525663009016522441277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d06c4617d6c57c39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5142824790116238162081 : Int) * (135635193446393564054399673566288158219597019458679211525663009016522441277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-697548035268324342915129233868085013132337509714888320430175909027670430723723556766129730617437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH2) = N3.frac (-697548035268324342915129233868085013132337509714888320430175909027670430723723556766129730617437) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-697548035268324342915129233868085013132337509714888320430175909027670430723723556766129730617437 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820262364723745408693337969173673309082644228578166651468320491284471583133375441088542014278729449 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH2)) = N3.frac (820262364723745408693337969173673309082644228578166651468320491284471583133375441088542014278729449) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820262364723745408693337969173673309082644228578166651468320491284471583133375441088542014278729449 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820262364723745408693337969173673309082644228578166651468320491284471583133375441088542014278729449 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH2)) = q11EdgeS001G007082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P07AtanDown ^ 2) 1 4 q11EdgeS001G007082P07AtanH2 q11EdgeS001G007082P07AtanH1 q11EdgeS001G007082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_330474c5d980535c : q11EdgeS001G007082P07AtanH0 = N3.frac (992760047855559591957803386864053005378737638333510547800741153378264680118586644248891449540736045571573404582839915008637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanH0_exact : hsum (-q11EdgeS001G007082P07AtanDown ^ 2) 0 6 = q11EdgeS001G007082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge8 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (-5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P07AtanH0 = N3.frac (992760047855559591957803386864053005378737638333510547800741153378264680118586644248891449540736045571573404582839915008637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_330474c5d980535c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P07AtanH1 = N3.frac (820262364723745408693337969173673309082644228578166651468320491284471583133375441088542014278729449) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a17eff3172357ee9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5142824790116238162081 : Int) * (820262364723745408693337969173673309082644228578166651468320491284471583133375441088542014278729449 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1406155207900215059725494357106566238199091905740504639062698889884654357897215683522011472117019531249316626667869941123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH1) = N3.frac (-1406155207900215059725494357106566238199091905740504639062698889884654357897215683522011472117019531249316626667869941123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1406155207900215059725494357106566238199091905740504639062698889884654357897215683522011472117019531249316626667869941123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992760047855559591957803386864053005378737638333510547800741153378264680118586644248891449540736045571573404582839915008637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH1)) = N3.frac (992760047855559591957803386864053005378737638333510547800741153378264680118586644248891449540736045571573404582839915008637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992760047855559591957803386864053005378737638333510547800741153378264680118586644248891449540736045571573404582839915008637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992760047855559591957803386864053005378737638333510547800741153378264680118586644248891449540736045571573404582839915008637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P07AtanDown ^ 2)) * q11EdgeS001G007082P07AtanH1)) = q11EdgeS001G007082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P07AtanDown ^ 2) 0 5 q11EdgeS001G007082P07AtanH1 q11EdgeS001G007082P07AtanH0 q11EdgeS001G007082P07AtanH1_exact hBridge33
theorem q11EdgeS001G007082P07AtanP0_exact : (q11EdgeS001G007082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G007082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b89501f3022b3b3b : q11EdgeS001G007082P07AtanP1 = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanP1_exact : (q11EdgeS001G007082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G007082P07AtanP1 = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b89501f3022b3b3b
  have hBridge2 : q11EdgeS001G007082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge10 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5142824790116238162081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P07AtanP0 * (q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5142824790116238162081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5142824790116238162081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P07AtanP0 * (q11EdgeS001G007082P07AtanDown ^ 2)) = q11EdgeS001G007082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P07AtanDown ^ 2) 0 q11EdgeS001G007082P07AtanP0 q11EdgeS001G007082P07AtanP1 q11EdgeS001G007082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f3502c4eae02d861 : q11EdgeS001G007082P07AtanP2 = N3.frac (26448646821834129103001920886303968826250561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanP2_exact : (q11EdgeS001G007082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G007082P07AtanP2 = N3.frac (26448646821834129103001920886303968826250561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3502c4eae02d861
  have hBridge2 : q11EdgeS001G007082P07AtanP1 = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b89501f3022b3b3b
  have hBridge3 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge10 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5142824790116238162081 : Int) * (5142824790116238162081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26448646821834129103001920886303968826250561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P07AtanP1 * (q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (26448646821834129103001920886303968826250561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26448646821834129103001920886303968826250561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26448646821834129103001920886303968826250561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P07AtanP1 * (q11EdgeS001G007082P07AtanDown ^ 2)) = q11EdgeS001G007082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P07AtanDown ^ 2) 1 q11EdgeS001G007082P07AtanP1 q11EdgeS001G007082P07AtanP2 q11EdgeS001G007082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_38f5715909e77113 : q11EdgeS001G007082P07AtanP3 = N3.frac (136020756540357614515078223180075038778665127763666474037035177441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanP3_exact : (q11EdgeS001G007082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G007082P07AtanP3 = N3.frac (136020756540357614515078223180075038778665127763666474037035177441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38f5715909e77113
  have hBridge2 : q11EdgeS001G007082P07AtanP2 = N3.frac (26448646821834129103001920886303968826250561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3502c4eae02d861
  have hBridge3 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge10 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26448646821834129103001920886303968826250561 : Int) * (5142824790116238162081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (136020756540357614515078223180075038778665127763666474037035177441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P07AtanP2 * (q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (136020756540357614515078223180075038778665127763666474037035177441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136020756540357614515078223180075038778665127763666474037035177441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (136020756540357614515078223180075038778665127763666474037035177441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P07AtanP2 * (q11EdgeS001G007082P07AtanDown ^ 2)) = q11EdgeS001G007082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P07AtanDown ^ 2) 2 q11EdgeS001G007082P07AtanP2 q11EdgeS001G007082P07AtanP3 q11EdgeS001G007082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c049593344431d35 : q11EdgeS001G007082P07AtanP4 = N3.frac (699530918706116578138526444173348724215529395778798041375371525317566235742085552814721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanP4_exact : (q11EdgeS001G007082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G007082P07AtanP4 = N3.frac (699530918706116578138526444173348724215529395778798041375371525317566235742085552814721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c049593344431d35
  have hBridge2 : q11EdgeS001G007082P07AtanP3 = N3.frac (136020756540357614515078223180075038778665127763666474037035177441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38f5715909e77113
  have hBridge3 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge10 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136020756540357614515078223180075038778665127763666474037035177441 : Int) * (5142824790116238162081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (699530918706116578138526444173348724215529395778798041375371525317566235742085552814721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P07AtanP3 * (q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (699530918706116578138526444173348724215529395778798041375371525317566235742085552814721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (699530918706116578138526444173348724215529395778798041375371525317566235742085552814721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (699530918706116578138526444173348724215529395778798041375371525317566235742085552814721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P07AtanP3 * (q11EdgeS001G007082P07AtanDown ^ 2)) = q11EdgeS001G007082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P07AtanDown ^ 2) 3 q11EdgeS001G007082P07AtanP3 q11EdgeS001G007082P07AtanP4 q11EdgeS001G007082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e4c20fa767bbd4b : q11EdgeS001G007082P07AtanP5 = N3.frac (3597564950174603250990018264780996014298824186650823199072462299820048039162837086423043031534636025360794401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanP5_exact : (q11EdgeS001G007082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G007082P07AtanP5 = N3.frac (3597564950174603250990018264780996014298824186650823199072462299820048039162837086423043031534636025360794401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e4c20fa767bbd4b
  have hBridge2 : q11EdgeS001G007082P07AtanP4 = N3.frac (699530918706116578138526444173348724215529395778798041375371525317566235742085552814721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c049593344431d35
  have hBridge3 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge10 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (699530918706116578138526444173348724215529395778798041375371525317566235742085552814721 : Int) * (5142824790116238162081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3597564950174603250990018264780996014298824186650823199072462299820048039162837086423043031534636025360794401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P07AtanP4 * (q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (3597564950174603250990018264780996014298824186650823199072462299820048039162837086423043031534636025360794401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3597564950174603250990018264780996014298824186650823199072462299820048039162837086423043031534636025360794401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3597564950174603250990018264780996014298824186650823199072462299820048039162837086423043031534636025360794401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P07AtanP4 * (q11EdgeS001G007082P07AtanDown ^ 2)) = q11EdgeS001G007082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P07AtanDown ^ 2) 4 q11EdgeS001G007082P07AtanP4 q11EdgeS001G007082P07AtanP5 q11EdgeS001G007082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_06ecbb1e5a3f6b6d : q11EdgeS001G007082P07AtanP6 = N3.frac (18501646209811238765381378196606937490001951283638122341472605505420815396467774175897214222616517375285322756037230436086355308481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanP6_exact : (q11EdgeS001G007082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G007082P07AtanP6 = N3.frac (18501646209811238765381378196606937490001951283638122341472605505420815396467774175897214222616517375285322756037230436086355308481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_06ecbb1e5a3f6b6d
  have hBridge2 : q11EdgeS001G007082P07AtanP5 = N3.frac (3597564950174603250990018264780996014298824186650823199072462299820048039162837086423043031534636025360794401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e4c20fa767bbd4b
  have hBridge3 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71713490991 : Int) * (71713490991 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5142824790116238162081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P07AtanDown ^ 2) = (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanDown) := pow_two q11EdgeS001G007082P07AtanDown
  have hBridge10 : (q11EdgeS001G007082P07AtanDown ^ 2) = N3.frac (5142824790116238162081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3597564950174603250990018264780996014298824186650823199072462299820048039162837086423043031534636025360794401 : Int) * (5142824790116238162081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18501646209811238765381378196606937490001951283638122341472605505420815396467774175897214222616517375285322756037230436086355308481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P07AtanP5 * (q11EdgeS001G007082P07AtanDown ^ 2)) = N3.frac (18501646209811238765381378196606937490001951283638122341472605505420815396467774175897214222616517375285322756037230436086355308481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18501646209811238765381378196606937490001951283638122341472605505420815396467774175897214222616517375285322756037230436086355308481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18501646209811238765381378196606937490001951283638122341472605505420815396467774175897214222616517375285322756037230436086355308481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P07AtanP5 * (q11EdgeS001G007082P07AtanDown ^ 2)) = q11EdgeS001G007082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P07AtanDown ^ 2) 5 q11EdgeS001G007082P07AtanP5 q11EdgeS001G007082P07AtanP6 q11EdgeS001G007082P07AtanP5_exact hBridge19
def q11EdgeS001G007082P07AtanSeries : QI := ⟨((1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561 : Rat) / (5005 * 2 ^ 520)), ((1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G007082P07AtanShifted : QI := ⟨((1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561 : Rat) / (5005 * 2 ^ 520)), ((1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G007082P07AtanPositive : QI := ⟨((493356006408072636689534977881435499671198735149670447750832545037569120485987478108299958943681995423443977469108196555360368295358645173258539828089342475613465694704156173 : Rat) / (95462799072265625 * 2 ^ 520)), ((493356006408370667032205593784059167335229675718423981657741308399265169486129462304604087911532567511095303771380622377714015343133031393890009851840856352209054999227482611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G007082P07AtanValue : QI := ⟨((1655496767219 : Rat) / 1099511627776), ((1655496767221 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_db2c936ddb662485 : q11EdgeS001G007082P07AtanSeries.lo = N3.frac (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74b7c4a20b645864 : q11EdgeS001G007082P07AtanSeries.hi = N3.frac (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanSeries_exact : atser q11EdgeS001G007082P07AtanRatio = q11EdgeS001G007082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082P07AtanRatio q11EdgeS001G007082P07AtanDown q11EdgeS001G007082P07AtanUp q11EdgeS001G007082P07AtanH0 q11EdgeS001G007082P07AtanP6 q11EdgeS001G007082P07AtanSeries
    q11EdgeS001G007082P07AtanDown_exact q11EdgeS001G007082P07AtanUp_exact q11EdgeS001G007082P07AtanH0_exact q11EdgeS001G007082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P07AtanDown = N3.frac (71713490991) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082P07AtanUp = N3.frac (4482093187) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G007082P07AtanH0 = N3.frac (992760047855559591957803386864053005378737638333510547800741153378264680118586644248891449540736045571573404582839915008637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_330474c5d980535c
  have hBridge7 : q11EdgeS001G007082P07AtanP6 = N3.frac (18501646209811238765381378196606937490001951283638122341472605505420815396467774175897214222616517375285322756037230436086355308481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_06ecbb1e5a3f6b6d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (71713490991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71713490991 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (71713490991 : Int) * (992760047855559591957803386864053005378737638333510547800741153378264680118586644248891449540736045571573404582839915008637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (71194288748114401667129569236024552942974576169582824923111925565915133352897760123995798928376505491605994795246688358167095186689267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanH0) = N3.frac (71194288748114401667129569236024552942974576169582824923111925565915133352897760123995798928376505491605994795246688358167095186689267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (71713490991 : Int) * (18501646209811238765381378196606937490001951283638122341472605505420815396467774175897214222616517375285322756037230436086355308481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1326817638785967567011727427981535438457355085951603372239351520586292646598465816585027321495606687240318959519603215738869842712777219394671 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanP6) = N3.frac (1326817638785967567011727427981535438457355085951603372239351520586292646598465816585027321495606687240318959519603215738869842712777219394671) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1326817638785967567011727427981535438457355085951603372239351520586292646598465816585027321495606687240318959519603215738869842712777219394671 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1326817638785967567011727427981535438457355085951603372239351520586292646598465816585027321495606687240318959519603215738869842712777219394671 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanP6) / (13 : Rat)) = N3.frac (1326817638785967567011727427981535438457355085951603372239351520586292646598465816585027321495606687240318959519603215738869842712777219394671) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((71194288748114401667129569236024552942974576169582824923111925565915133352897760123995798928376505491605994795246688358167095186689267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1326817638785967567011727427981535438457355085951603372239351520586292646598465816585027321495606687240318959519603215738869842712777219394671 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanH0) - ((q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanP6) / (13 : Rat))) = N3.frac (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((71194288748114401667129569236024552942974576169582824923111925565915133352897760123995798928376505491605994795246688358167095186689267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1326817638785967567011727427981535438457355085951603372239351520586292646598465816585027321495606687240318959519603215738869842712777219394671 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1118891980397032581641083179345716305562693115337446097883489416538764020910643300075794174732957799044722771749215035452838026824157882014875878977831658517231 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanH0) + ((q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanP6) / (13 : Rat))) = N3.frac (1118891980397032581641083179345716305562693115337446097883489416538764020910643300075794174732957799044722771749215035452838026824157882014875878977831658517231) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4482093187 : Int) * 1099511627776 - (71713490991 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G007082P07AtanUp - q11EdgeS001G007082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1118891980397032581641083179345716305562693115337446097883489416538764020910643300075794174732957799044722771749215035452838026824157882014875878977831658517231 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanH0) + ((q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P07AtanUp - q11EdgeS001G007082P07AtanDown)) = N3.frac (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082P07AtanSeries.lo = N3.frac (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db2c936ddb662485
  have hBridge52 : q11EdgeS001G007082P07AtanSeries.hi = N3.frac (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74b7c4a20b645864
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanH0) - ((q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanP6) / (13 : Rat))) = q11EdgeS001G007082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanH0) + ((q11EdgeS001G007082P07AtanDown * q11EdgeS001G007082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P07AtanUp - q11EdgeS001G007082P07AtanDown)) = q11EdgeS001G007082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_613458bf8b5d3724 : q11EdgeS001G007082P07AtanShifted.lo = N3.frac (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a541008fec8b8dee : q11EdgeS001G007082P07AtanShifted.hi = N3.frac (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanShifted_exact : atanS q11EdgeS001G007082P07AtanReduced = q11EdgeS001G007082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082P07AtanReduced q11EdgeS001G007082P07AtanRatio q11EdgeS001G007082P07AtanIndex q11EdgeS001G007082P07AtanSeries q11EdgeS001G007082P07AtanShifted
    q11EdgeS001G007082P07AtanIndex_exact q11EdgeS001G007082P07AtanRatio_exact q11EdgeS001G007082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P07AtanSeries.lo = N3.frac (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db2c936ddb662485
  have hBridge5 : q11EdgeS001G007082P07AtanSeries.hi = N3.frac (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74b7c4a20b645864
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082P07AtanSeries.lo) = N3.frac (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082P07AtanSeries.hi) = N3.frac (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082P07AtanShifted.lo = N3.frac (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_613458bf8b5d3724
  have hBridge17 : q11EdgeS001G007082P07AtanShifted.hi = N3.frac (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a541008fec8b8dee
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082P07AtanSeries.lo) = q11EdgeS001G007082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082P07AtanSeries.hi) = q11EdgeS001G007082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a9e7a0377ff7bd0c : q11EdgeS001G007082P07AtanPositive.lo = N3.frac (493356006408072636689534977881435499671198735149670447750832545037569120485987478108299958943681995423443977469108196555360368295358645173258539828089342475613465694704156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17462233758761fa : q11EdgeS001G007082P07AtanPositive.hi = N3.frac (493356006408370667032205593784059167335229675718423981657741308399265169486129462304604087911532567511095303771380622377714015343133031393890009851840856352209054999227482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P07AtanPositive_exact : atanP q11EdgeS001G007082P07AtanMagnitude = q11EdgeS001G007082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082P07AtanMagnitude q11EdgeS001G007082P07AtanReduced q11EdgeS001G007082P07AtanShifted q11EdgeS001G007082P07AtanPositive
    q11EdgeS001G007082P07AtanReduced_exact q11EdgeS001G007082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P07AtanMagnitude = N3.frac (799816210072111542923) (52166444743750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52166444743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52166444743749999999 rfl
  have hInt7 : (1 : Int) * 52166444743750000000 < (799816210072111542923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 747649765328361542922 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082P07AtanShifted.lo = N3.frac (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_613458bf8b5d3724
  have hBridge24 : q11EdgeS001G007082P07AtanShifted.hi = N3.frac (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a541008fec8b8dee
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1118891980412656933135414720463781199697807912697717831587527597148814101493568285628587101661659931090555549064869969243100666971749599133150716845789640848111 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493356006408072636689534977881435499671198735149670447750832545037569120485987478108299958943681995423443977469108196555360368295358645173258539828089342475613465694704156173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P07AtanShifted.hi) = N3.frac (493356006408072636689534977881435499671198735149670447750832545037569120485987478108299958943681995423443977469108196555360368295358645173258539828089342475613465694704156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1118891980397031559991501314150689706532573569555158485720073233804167396609972448630456293914279028573685220132065860407239196729681763085096990139372724620561 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493356006408370667032205593784059167335229675718423981657741308399265169486129462304604087911532567511095303771380622377714015343133031393890009851840856352209054999227482611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P07AtanShifted.lo) = N3.frac (493356006408370667032205593784059167335229675718423981657741308399265169486129462304604087911532567511095303771380622377714015343133031393890009851840856352209054999227482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082P07AtanPositive.lo = N3.frac (493356006408072636689534977881435499671198735149670447750832545037569120485987478108299958943681995423443977469108196555360368295358645173258539828089342475613465694704156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9e7a0377ff7bd0c
  have hBridge46 : q11EdgeS001G007082P07AtanPositive.hi = N3.frac (493356006408370667032205593784059167335229675718423981657741308399265169486129462304604087911532567511095303771380622377714015343133031393890009851840856352209054999227482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17462233758761fa
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (493356006408072636689534977881435499671198735149670447750832545037569120485987478108299958943681995423443977469108196555360368295358645173258539828089342475613465694704156173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493356006408072636689534977881435499671198735149670447750832545037569120485987478108299958943681995423443977469108196555360368295358645173258539828089342475613465694704156173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P07AtanShifted.hi) = q11EdgeS001G007082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (493356006408370667032205593784059167335229675718423981657741308399265169486129462304604087911532567511095303771380622377714015343133031393890009851840856352209054999227482611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493356006408370667032205593784059167335229675718423981657741308399265169486129462304604087911532567511095303771380622377714015343133031393890009851840856352209054999227482611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P07AtanShifted.lo) = q11EdgeS001G007082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082P07AtanValue_exact : atanI q11EdgeS001G007082P07AtanArgument = q11EdgeS001G007082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082P07AtanArgument q11EdgeS001G007082P07AtanMagnitude q11EdgeS001G007082P07AtanPositive q11EdgeS001G007082P07AtanValue
    q11EdgeS001G007082P07AtanMagnitude_exact q11EdgeS001G007082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P07AtanArgument = N3.frac (799816210072111542923) (52166444743750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52166444743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52166444743749999999 rfl
  have hInt7 : (0 : Int) * 52166444743750000000 ≤ (799816210072111542923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799816210072111542923 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P07AtanPositive.lo = N3.frac (493356006408072636689534977881435499671198735149670447750832545037569120485987478108299958943681995423443977469108196555360368295358645173258539828089342475613465694704156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9e7a0377ff7bd0c
  have hBridge10 : q11EdgeS001G007082P07AtanPositive.hi = N3.frac (493356006408370667032205593784059167335229675718423981657741308399265169486129462304604087911532567511095303771380622377714015343133031393890009851840856352209054999227482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17462233758761fa
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1655496767219 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (493356006408072636689534977881435499671198735149670447750832545037569120485987478108299958943681995423443977469108196555360368295358645173258539828089342475613465694704156173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 174913594341434990037523618200849953490509661040629158624829538141892357635006156190284826208632757028755242151711021278168703124063109590142122463818315768901416527748661248 rfl
  have hInt13 : (493356006408072636689534977881435499671198735149670447750832545037569120485987478108299958943681995423443977469108196555360368295358645173258539828089342475613465694704156173 : Int) * 1099511627776 < ((1655496767219 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152752805508968811150796670451592721646376207768281626802447927804530635385101766753530510033190249102048514929457741829853944256180018254496063147878221831098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G007082P07AtanPositive.lo) = N3.frac (1655496767219) 1099511627776 := root129_rdn_cert (1655496767219 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1655496767221 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (493356006408370667032205593784059167335229675718423981657741308399265169486129462304604087911532567511095303771380622377714015343133031393890009851840856352209054999227482611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 174935021687439150947423671970322228732137101569381629335164756489439663411718197837686777993150082234829408806816131198738287189632262172280341451990163647319828135344603135 rfl
  have hInt17 : (493356006408370667032205593784059167335229675718423981657741308399265169486129462304604087911532567511095303771380622377714015343133031393890009851840856352209054999227482611 : Int) * 1099511627776 ≤ (1655496767221 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 152731378162964650240896616682120446404748767239529156092112709456983329608389725106128558248672923895974348274352631909284360190610865672357844159706373952680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G007082P07AtanPositive.hi) = N3.frac (1655496767221) 1099511627776 := root129_rup_cert (1655496767221 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082P07AtanValue.lo = N3.frac (1655496767219) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G007082P07AtanValue.hi = N3.frac (1655496767221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655496767219 : Int) * 1099511627776 = (1655496767219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082P07AtanPositive.lo) = q11EdgeS001G007082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655496767221 : Int) * 1099511627776 = (1655496767221 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082P07AtanPositive.hi) = q11EdgeS001G007082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082P07 : EV := ⟨⟨((-919511739055 : Rat) / 1099511627776), ((-229877934763 : Rat) / 274877906944)⟩, ⟨((544093851577 : Rat) / 2199023255552), ((544093851579 : Rat) / 2199023255552)⟩, ⟨((1655496767219 : Rat) / 1099511627776), ((1655496767221 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G007082P07AtU_exact : edge q11EdgeS001G007082P07U q11EdgeS001G007082Y = q11EdgeS001G007082P07 := by
  refine q11Edge082_exact q11EdgeS001G007082P07U q11EdgeS001G007082Y q11EdgeS001G007082P07LogArgument q11EdgeS001G007082P07AtanArgument q11EdgeS001G007082P07LogValue q11EdgeS001G007082P07AtanValue q11EdgeS001G007082P07
    q11EdgeS001G007082P07LogArgument_exact q11EdgeS001G007082P07AtanArgument_exact q11EdgeS001G007082P07LogValue_exact q11EdgeS001G007082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P07U = N3.frac (799816210072111542923) (625830293230778275625) := rfl
  have hBridge5 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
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
  have hInt17 : 0 < (625830293230778275625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625830293230778275624 rfl
  have hInt18 : (0 : Int) * 625830293230778275625 ≤ (799816210072111542923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799816210072111542923 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082P07LogValue.lo = N3.frac (544093851577) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G007082P07LogValue.hi = N3.frac (544093851579) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544093851577 : Int) * (2199023255552 : Int) = (544093851577 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.lo) = N3.frac (544093851577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544093851579 : Int) * (2199023255552 : Int) = (544093851579 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.hi) = N3.frac (544093851579) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082P07AtanValue.lo = N3.frac (1655496767219) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G007082P07AtanValue.hi = N3.frac (1655496767221) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544093851577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654929403975 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654929403975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625830293230778275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55048614753736353268462570700800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (799816210072111542923 : Int) * (-1654929403975 : Int) * (55048614753736353268462570700800 : Int) = (-52945574552967317899971120772757 : Int) * 625830293230778275625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.lo) - (1 : Rat))) = N3.frac (-52945574552967317899971120772757) (55048614753736353268462570700800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (1655496767219 : Int) * (8601346055271305198197276672 : Int) = (1079517257882333998189140625 : Int) * 1001328469169245241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082P07AtanValue.lo) = N3.frac (1079517257882333998189140625) (8601346055271305198197276672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55048614753736353268462570700800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55048614753736353268462570700800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-52945574552967317899971120772757 : Int) * 8601346055271305198197276672 + (1079517257882333998189140625 : Int) * 55048614753736353268462570700800) * (55048614753736353268462570700800 : Int) = (-46036664102520380311560620772757 : Int) * 55048614753736353268462570700800 * 8601346055271305198197276672 := rfl
  have hBridge57 : ((q11EdgeS001G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P07AtanValue.lo)) = N3.frac (-46036664102520380311560620772757) (55048614753736353268462570700800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544093851579 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654929403973 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654929403973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625830293230778275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376215368843408831711564267520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (799816210072111542923 : Int) * (-1654929403973 : Int) * (1376215368843408831711564267520000 : Int) = (-1323639363822583315079133796233079 : Int) * 625830293230778275625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1323639363822583315079133796233079) (1376215368843408831711564267520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (1655496767221 : Int) * (8601346055271305198197276672 : Int) = (1079517257883638159307734375 : Int) * 1001328469169245241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082P07AtanValue.hi) = N3.frac (1079517257883638159307734375) (8601346055271305198197276672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376215368843408831711564267520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376215368843408831711564267520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1323639363822583315079133796233079 : Int) * 8601346055271305198197276672 + (1079517257883638159307734375 : Int) * 1376215368843408831711564267520000) * (1376215368843408831711564267520000 : Int) = (-1150916602561201209589896296233079 : Int) * 1376215368843408831711564267520000 * 8601346055271305198197276672 := rfl
  have hBridge77 : ((q11EdgeS001G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P07AtanValue.hi)) = N3.frac (-1150916602561201209589896296233079) (1376215368843408831711564267520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55048614753736353268462570700800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-919511739055 : Int) * 55048614753736353268462570700800 ≤ (-46036664102520380311560620772757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37715252279251494513410014445568 rfl
  have hInt80 : (-46036664102520380311560620772757 : Int) * 1099511627776 < ((-919511739055 : Int)+1) * 55048614753736353268462570700800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17333362474484858755052556255231 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P07AtanValue.lo))) = N3.frac (-919511739055) 1099511627776 := root129_rdn_cert (-919511739055 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376215368843408831711564267520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-919511739052 : Int)-1) * 1376215368843408831711564267520000 < (-1150916602561201209589896296233079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178695465712456044023135072157695 rfl
  have hInt84 : (-1150916602561201209589896296233079 : Int) * 1099511627776 ≤ (-919511739052 : Int) * 1376215368843408831711564267520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1197519903130952787688429195362304 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P07AtanValue.hi))) = N3.frac (-919511739052) 1099511627776 := root129_rup_cert (-919511739052 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082P07.g.lo = N3.frac (-919511739055) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-919511739055 : Int) * 1099511627776 = (-919511739055 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P07AtanValue.lo))) = q11EdgeS001G007082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082P07.g.hi = N3.frac (-229877934763) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-919511739052 : Int) * 274877906944 = (-229877934763 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P07AtanValue.hi))) = q11EdgeS001G007082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082P07.l.lo = N3.frac (544093851577) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544093851577 : Int) * 2199023255552 = (544093851577 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.lo) = q11EdgeS001G007082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082P07.l.hi = N3.frac (544093851579) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544093851579 : Int) * 2199023255552 = (544093851579 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P07LogValue.hi) = q11EdgeS001G007082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082P07.a.lo = N3.frac (1655496767219) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1655496767219 : Int) * 1099511627776 = (1655496767219 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G007082P07AtanValue.lo = q11EdgeS001G007082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082P07.a.hi = N3.frac (1655496767221) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1655496767221 : Int) * 1099511627776 = (1655496767221 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G007082P07AtanValue.hi = q11EdgeS001G007082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082P07_exact : edge (q11EdgeS001G007082X - pinnedEdge 7) q11EdgeS001G007082Y = q11EdgeS001G007082P07 := by
  rw [q11EdgeS001G007082P07U_exact]
  exact q11EdgeS001G007082P07AtU_exact

end Li2Lean.P0.Q11Data
end
