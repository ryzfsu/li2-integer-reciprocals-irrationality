/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G030.Coordinates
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
def q11EdgeS001G030082P07U : Rat := ((31941605023023239867 : Rat) / 25073239473789805625)
def q11EdgeS001G030082P07LogArgument : Rat := ((1029868009559351459785565143973418177689 : Rat) / 628667337710011288875118664175281640625)
def q11EdgeS001G030082P07AtanArgument : Rat := ((31941605023023239867 : Rat) / 3098689741250000000)
theorem q11EdgeS001G030082P07U_exact : q11EdgeS001G030082X - pinnedEdge 7 = q11EdgeS001G030082P07U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25073239473789805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 32 - (36 : Int) * 200585915790318445000) * (25073239473789805625 : Int) = (31941605023023239867 : Int) * 200585915790318445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G030082X - pinnedEdge 7) = N3.frac (31941605023023239867) (25073239473789805625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082P07U = N3.frac (31941605023023239867) (25073239473789805625) := rfl
  have hInt9 : (25073239473789805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25073239473789805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31941605023023239867 : Int) * 25073239473789805625 = (31941605023023239867 : Int) * 25073239473789805625 := rfl
  have hBridge12 : (q11EdgeS001G030082X - pinnedEdge 7) = q11EdgeS001G030082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082P07LogArgument_exact : q11EdgeS001G030082P07U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082P07LogArgument := by
  have hBridge1 : q11EdgeS001G030082P07U = N3.frac (31941605023023239867) (25073239473789805625) := rfl
  have hInt2 : (25073239473789805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25073239473789805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (628667337710011288875118664175281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31941605023023239867 : Int) * (31941605023023239867 : Int) * (628667337710011288875118664175281640625 : Int) = (1020266131446823467834002643973418177689 : Int) * 25073239473789805625 * 25073239473789805625 := rfl
  have hBridge6 : (q11EdgeS001G030082P07U * q11EdgeS001G030082P07U) = N3.frac (1020266131446823467834002643973418177689) (628667337710011288875118664175281640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07U ^ 2) = (q11EdgeS001G030082P07U * q11EdgeS001G030082P07U) := pow_two q11EdgeS001G030082P07U
  have hBridge8 : (q11EdgeS001G030082P07U ^ 2) = N3.frac (1020266131446823467834002643973418177689) (628667337710011288875118664175281640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt10 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957903586000000 : Int) * (4957903586000000 : Int) * (1609388384537628899520303780288721 : Int) = (24580807968071659396000000000000 : Int) * 40117183158063689 * 40117183158063689 := rfl
  have hBridge14 : (q11EdgeS001G030082Y * q11EdgeS001G030082Y) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G030082Y ^ 2) = (q11EdgeS001G030082Y * q11EdgeS001G030082Y) := pow_two q11EdgeS001G030082Y
  have hBridge16 : (q11EdgeS001G030082Y ^ 2) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := hBridge15.trans hBridge14
  have hInt17 : (628667337710011288875118664175281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (628667337710011288875118664175281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1020266131446823467834002643973418177689 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 628667337710011288875118664175281640625) * (628667337710011288875118664175281640625 : Int) = (1029868009559351459785565143973418177689 : Int) * 628667337710011288875118664175281640625 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082P07U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (1029868009559351459785565143973418177689) (628667337710011288875118664175281640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082P07LogArgument = N3.frac (1029868009559351459785565143973418177689) (628667337710011288875118664175281640625) := rfl
  have hInt23 : (628667337710011288875118664175281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (628667337710011288875118664175281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1029868009559351459785565143973418177689 : Int) * 628667337710011288875118664175281640625 = (1029868009559351459785565143973418177689 : Int) * 628667337710011288875118664175281640625 := rfl
  have hBridge26 : ((q11EdgeS001G030082P07U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082P07AtanArgument_exact : q11EdgeS001G030082P07U / q11EdgeS001G030082Y = q11EdgeS001G030082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G030082P07U = N3.frac (31941605023023239867) (25073239473789805625) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (25073239473789805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3098689741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31941605023023239867 : Int) * 40117183158063689 * (3098689741250000000 : Int) = (31941605023023239867 : Int) * 25073239473789805625 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082P07U / q11EdgeS001G030082Y) = N3.frac (31941605023023239867) (3098689741250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082P07AtanArgument = N3.frac (31941605023023239867) (3098689741250000000) := rfl
  have hInt10 : (3098689741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3098689741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31941605023023239867 : Int) * 3098689741250000000 = (31941605023023239867 : Int) * 3098689741250000000 := rfl
  have hBridge13 : (q11EdgeS001G030082P07U / q11EdgeS001G030082Y) = q11EdgeS001G030082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082P07LogK : Int := 1
def q11EdgeS001G030082P07LogDown : Rat := ((900597011855 : Rat) / 1099511627776)
def q11EdgeS001G030082P07LogUp : Rat := ((56287313241 : Rat) / 68719476736)
def q11EdgeS001G030082P07LogY : Rat := ((-198914615921 : Rat) / 2000108639631)
theorem q11EdgeS001G030082P07LogK_exact : logRed q11EdgeS001G030082P07LogArgument = q11EdgeS001G030082P07LogK := by
  have hBridge1 : q11EdgeS001G030082P07LogArgument = N3.frac (1029868009559351459785565143973418177689) (628667337710011288875118664175281640625) := rfl
  have hInt2 : (628667337710011288875118664175281640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (141317967996390740001580620634856445334 : Int) * 1029868009559351459785565143973418177689 + (-231503763096005697316735720494370551349 : Int) * 628667337710011288875118664175281640625 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082P07LogArgument.num = (1029868009559351459785565143973418177689 : Int) ∧ q11EdgeS001G030082P07LogArgument.den = (628667337710011288875118664175281640625 : Nat) := N3.canonical hInt2 (141317967996390740001580620634856445334) (-231503763096005697316735720494370551349) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1029868009559351459785565143973418177689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1029868009559351459785565143973418177689 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1029868009559351459785565143973418177689 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 628667337710011288875118664175281640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (628667337710011288875118664175281640625 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 628667337710011288875118664175281640625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (628667337710011288875118664175281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1257334675420022577750237328350563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1029868009559351459785565143973418177689 : Int) * 1 * (1257334675420022577750237328350563281250 : Int) = (1029868009559351459785565143973418177689 : Int) * 628667337710011288875118664175281640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082P07LogArgument / pow2z (1 : Int)) = N3.frac (1029868009559351459785565143973418177689) (1257334675420022577750237328350563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1257334675420022577750237328350563281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257334675420022577750237328350563281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1029868009559351459785565143973418177689 : Int) * 3 ≤ (4 : Int) * 1257334675420022577750237328350563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1939734673002035931644253881481998591933 rfl
  have hBridge42 : (q11EdgeS001G030082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1257334675420022577750237328350563281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257334675420022577750237328350563281249 rfl
  have hInt45 : (2 : Int) * 1257334675420022577750237328350563281250 ≤ (1029868009559351459785565143973418177689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574934677838009223856220775219127970567 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G030082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1029868009559351459785565143973418177689 : Int) - (Nat.log2 628667337710011288875118664175281640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G030082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G030082P07LogDown_exact : rdn (q11EdgeS001G030082P07LogArgument / pow2z q11EdgeS001G030082P07LogK) = q11EdgeS001G030082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G030082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P07LogArgument = N3.frac (1029868009559351459785565143973418177689) (628667337710011288875118664175281640625) := rfl
  have hInt10 : (628667337710011288875118664175281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1257334675420022577750237328350563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1029868009559351459785565143973418177689 : Int) * 1 * (1257334675420022577750237328350563281250 : Int) = (1029868009559351459785565143973418177689 : Int) * 628667337710011288875118664175281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P07LogArgument / pow2z q11EdgeS001G030082P07LogK) = N3.frac (1029868009559351459785565143973418177689) (1257334675420022577750237328350563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1257334675420022577750237328350563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900597011855 : Int) * 1257334675420022577750237328350563281250 ≤ (1029868009559351459785565143973418177689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83001473210388928705050025746046670914 rfl
  have hInt18 : (1029868009559351459785565143973418177689 : Int) * 1099511627776 < ((900597011855 : Int)+1) * 1257334675420022577750237328350563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1174333202209633649045187302604516610335 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082P07LogArgument / pow2z q11EdgeS001G030082P07LogK)) = N3.frac (900597011855) 1099511627776 := root129_rdn_cert (900597011855 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P07LogDown = N3.frac (900597011855) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900597011855 : Int) * 1099511627776 = (900597011855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082P07LogArgument / pow2z q11EdgeS001G030082P07LogK)) = q11EdgeS001G030082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P07LogUp_exact : rup (q11EdgeS001G030082P07LogArgument / pow2z q11EdgeS001G030082P07LogK) = q11EdgeS001G030082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G030082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P07LogArgument = N3.frac (1029868009559351459785565143973418177689) (628667337710011288875118664175281640625) := rfl
  have hInt10 : (628667337710011288875118664175281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1257334675420022577750237328350563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1029868009559351459785565143973418177689 : Int) * 1 * (1257334675420022577750237328350563281250 : Int) = (1029868009559351459785565143973418177689 : Int) * 628667337710011288875118664175281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P07LogArgument / pow2z q11EdgeS001G030082P07LogK) = N3.frac (1029868009559351459785565143973418177689) (1257334675420022577750237328350563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1257334675420022577750237328350563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900597011856 : Int)-1) * 1257334675420022577750237328350563281250 < (1029868009559351459785565143973418177689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83001473210388928705050025746046670913 rfl
  have hInt18 : (1029868009559351459785565143973418177689 : Int) * 1099511627776 ≤ (900597011856 : Int) * 1257334675420022577750237328350563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174333202209633649045187302604516610336 rfl
  have hBridge19 : (rup (q11EdgeS001G030082P07LogArgument / pow2z q11EdgeS001G030082P07LogK)) = N3.frac (900597011856) 1099511627776 := root129_rup_cert (900597011856 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P07LogUp = N3.frac (56287313241) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900597011856 : Int) * 68719476736 = (56287313241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082P07LogArgument / pow2z q11EdgeS001G030082P07LogK)) = q11EdgeS001G030082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P07LogY_exact : logCoordinate q11EdgeS001G030082P07LogDown = q11EdgeS001G030082P07LogY := by
  have hBridge1 : q11EdgeS001G030082P07LogDown = N3.frac (900597011855) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((900597011855 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-198914615921 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082P07LogDown - (1 : Rat)) = N3.frac (-198914615921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((900597011855 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2000108639631 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082P07LogDown + (1 : Rat)) = N3.frac (2000108639631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-198914615921 : Int) * 1099511627776 * (2000108639631 : Int) = (-198914615921 : Int) * 1099511627776 * (2000108639631 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082P07LogDown - (1 : Rat)) / (q11EdgeS001G030082P07LogDown + (1 : Rat))) = N3.frac (-198914615921) (2000108639631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082P07LogDown = ((q11EdgeS001G030082P07LogDown - (1 : Rat)) / (q11EdgeS001G030082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082P07LogDown = N3.frac (-198914615921) (2000108639631) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt23 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-198914615921 : Int) * 2000108639631 = (-198914615921 : Int) * 2000108639631 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082P07LogDown = q11EdgeS001G030082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082P07LogH0 : Rat := ((18845830900911176527741962978295532923245046030846624029289673359084573797430826569803969590677353120185465022806436389388892 : Rat) / 18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685)
def q11EdgeS001G030082P07LogH1 : Rat := ((1574478631799654967019192048030355909326428047298607764136987613727782840640207062893390614646413727 : Rat) / 4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085)
def q11EdgeS001G030082P07LogH2 : Rat := ((236414427335048373622810678652485123946608658482760683917598363114046371552 : Rat) / 1173715796769520149933842779762219346210568308379316453043888667438689323485)
def q11EdgeS001G030082P07LogH3 : Rat := ((59134473908164612514217817444164200141988477499517 : Rat) / 410755903287574052546413746613074424172812335966639)
def q11EdgeS001G030082P07LogH4 : Rat := ((1642995684942046451188220 : Rat) / 14668260091197421220659257)
def q11EdgeS001G030082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P07LogP1 : Rat := ((39567024426998946678241 : Rat) / 4000434570326569423816161)
def q11EdgeS001G030082P07LogP2 : Rat := ((1565549422006731324713464313895300727982854081 : Rat) / 16003476751463924125184951166743159383356324777921)
def q11EdgeS001G030082P07LogP3 : Rat := ((61944132222214420656092721720139371838206373933799003706617560751521 : Rat) / 64020861641973826360027787987030146156940089547962715620575745496655781281)
def q11EdgeS001G030082P07LogP4 : Rat := ((2450944992745610527028962055205227341847038134596851485966803606886451182474435918538354561 : Rat) / 256111268134646313904465984738017573401093185431925824246471110879622912905113732112846449969082241)
def q11EdgeS001G030082P07LogP5 : Rat := ((96976600397196327886292314326041493669594104144024427326022892390424859034918227110580465448659613946664841807201 : Rat) / 1024556370896016638134055164487957297862849722472516758851672869987422102458667689177576241023111392838425796736133073896801)
def q11EdgeS001G030082P07LogP6 : Rat := ((3837075516763182860228317064466088292067881698916177397866841062974002804243154188004594919446743181332700250098858229555471182303813441 : Rat) / 4098670725380755618197343673045362750167462050809327600199186875067711546015422854427169262567740082307975201316654579095964030694223769840510000961)
theorem q11EdgeS001G030082P07LogH6_exact : hsum (q11EdgeS001G030082P07LogY ^ 2) 6 0 = q11EdgeS001G030082P07LogH6 := by
  have hBridge1 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt2 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge6 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge8 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082P07LogH5_exact : hsum (q11EdgeS001G030082P07LogY ^ 2) 5 1 = q11EdgeS001G030082P07LogH5 := by
  have hBridge1 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt2 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge6 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge8 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39567024426998946678241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4000434570326569423816161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH6)) = q11EdgeS001G030082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P07LogY ^ 2) 5 0 q11EdgeS001G030082P07LogH6 q11EdgeS001G030082P07LogH5 q11EdgeS001G030082P07LogH6_exact hBridge32
theorem q11EdgeS001G030082P07LogH4_exact : hsum (q11EdgeS001G030082P07LogY ^ 2) 4 2 = q11EdgeS001G030082P07LogH4 := by
  have hBridge1 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt2 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge6 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge8 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P07LogH4 = N3.frac (1642995684942046451188220) (14668260091197421220659257) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44004780273592263661977771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39567024426998946678241 : Int) * (1 : Int) * (44004780273592263661977771 : Int) = (39567024426998946678241 : Int) * 4000434570326569423816161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH5) = N3.frac (39567024426998946678241) (44004780273592263661977771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44004780273592263661977771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14668260091197421220659257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44004780273592263661977771 + (39567024426998946678241 : Int) * 9) * (14668260091197421220659257 : Int) = (1642995684942046451188220 : Int) * 9 * 44004780273592263661977771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH5)) = N3.frac (1642995684942046451188220) (14668260091197421220659257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14668260091197421220659257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14668260091197421220659257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1642995684942046451188220 : Int) * 14668260091197421220659257 = (1642995684942046451188220 : Int) * 14668260091197421220659257 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH5)) = q11EdgeS001G030082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P07LogY ^ 2) 4 1 q11EdgeS001G030082P07LogH5 q11EdgeS001G030082P07LogH4 q11EdgeS001G030082P07LogH5_exact hBridge32
theorem q11EdgeS001G030082P07LogH3_exact : hsum (q11EdgeS001G030082P07LogY ^ 2) 3 3 = q11EdgeS001G030082P07LogH3 := by
  have hBridge1 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt2 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge6 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge8 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P07LogH3 = N3.frac (59134473908164612514217817444164200141988477499517) (410755903287574052546413746613074424172812335966639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P07LogH4 = N3.frac (1642995684942046451188220) (14668260091197421220659257) := rfl
  have hInt19 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14668260091197421220659257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58679414755367721792344820944724917738973190852377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39567024426998946678241 : Int) * (1642995684942046451188220 : Int) * (58679414755367721792344820944724917738973190852377 : Int) = (65008450399555817410428071348468914716469521020 : Int) * 4000434570326569423816161 * 14668260091197421220659257 := rfl
  have hBridge23 : ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH4) = N3.frac (65008450399555817410428071348468914716469521020) (58679414755367721792344820944724917738973190852377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58679414755367721792344820944724917738973190852377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (410755903287574052546413746613074424172812335966639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58679414755367721792344820944724917738973190852377 + (65008450399555817410428071348468914716469521020 : Int) * 7) * (410755903287574052546413746613074424172812335966639 : Int) = (59134473908164612514217817444164200141988477499517 : Int) * 7 * 58679414755367721792344820944724917738973190852377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH4)) = N3.frac (59134473908164612514217817444164200141988477499517) (410755903287574052546413746613074424172812335966639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (410755903287574052546413746613074424172812335966639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (410755903287574052546413746613074424172812335966639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59134473908164612514217817444164200141988477499517 : Int) * 410755903287574052546413746613074424172812335966639 = (59134473908164612514217817444164200141988477499517 : Int) * 410755903287574052546413746613074424172812335966639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH4)) = q11EdgeS001G030082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P07LogY ^ 2) 3 2 q11EdgeS001G030082P07LogH4 q11EdgeS001G030082P07LogH3 q11EdgeS001G030082P07LogH4_exact hBridge32
theorem q11EdgeS001G030082P07LogH2_exact : hsum (q11EdgeS001G030082P07LogY ^ 2) 2 4 = q11EdgeS001G030082P07LogH2 := by
  have hBridge1 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt2 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge6 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge8 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P07LogH2 = N3.frac (236414427335048373622810678652485123946608658482760683917598363114046371552) (1173715796769520149933842779762219346210568308379316453043888667438689323485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P07LogH3 = N3.frac (59134473908164612514217817444164200141988477499517) (410755903287574052546413746613074424172812335966639) := rfl
  have hInt19 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (410755903287574052546413746613074424172812335966639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234743159353904029986768555952443869242113661675863290608777733487737864697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39567024426998946678241 : Int) * (59134473908164612514217817444164200141988477499517 : Int) * (234743159353904029986768555952443869242113661675863290608777733487737864697 : Int) = (334253596228868727208424540008250940898999361379478661764125925261701371 : Int) * 4000434570326569423816161 * 410755903287574052546413746613074424172812335966639 := rfl
  have hBridge23 : ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH3) = N3.frac (334253596228868727208424540008250940898999361379478661764125925261701371) (234743159353904029986768555952443869242113661675863290608777733487737864697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234743159353904029986768555952443869242113661675863290608777733487737864697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1173715796769520149933842779762219346210568308379316453043888667438689323485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234743159353904029986768555952443869242113661675863290608777733487737864697 + (334253596228868727208424540008250940898999361379478661764125925261701371 : Int) * 5) * (1173715796769520149933842779762219346210568308379316453043888667438689323485 : Int) = (236414427335048373622810678652485123946608658482760683917598363114046371552 : Int) * 5 * 234743159353904029986768555952443869242113661675863290608777733487737864697 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH3)) = N3.frac (236414427335048373622810678652485123946608658482760683917598363114046371552) (1173715796769520149933842779762219346210568308379316453043888667438689323485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1173715796769520149933842779762219346210568308379316453043888667438689323485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1173715796769520149933842779762219346210568308379316453043888667438689323485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236414427335048373622810678652485123946608658482760683917598363114046371552 : Int) * 1173715796769520149933842779762219346210568308379316453043888667438689323485 = (236414427335048373622810678652485123946608658482760683917598363114046371552 : Int) * 1173715796769520149933842779762219346210568308379316453043888667438689323485 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH3)) = q11EdgeS001G030082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P07LogY ^ 2) 2 3 q11EdgeS001G030082P07LogH3 q11EdgeS001G030082P07LogH2 q11EdgeS001G030082P07LogH3_exact hBridge32
theorem q11EdgeS001G030082P07LogH1_exact : hsum (q11EdgeS001G030082P07LogY ^ 2) 1 5 = q11EdgeS001G030082P07LogH1 := by
  have hBridge1 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt2 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge6 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge8 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P07LogH1 = N3.frac (1574478631799654967019192048030355909326428047298607764136987613727782840640207062893390614646413727) (4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P07LogH2 = N3.frac (236414427335048373622810678652485123946608658482760683917598363114046371552) (1173715796769520149933842779762219346210568308379316453043888667438689323485) := rfl
  have hInt19 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1173715796769520149933842779762219346210568308379316453043888667438689323485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39567024426998946678241 : Int) * (236414427335048373622810678652485123946608658482760683917598363114046371552 : Int) * (4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 : Int) = (9354215421260826491899919075804071875303025214616615964108602796753928442289811092662309279800032 : Int) * 4000434570326569423816161 * 1173715796769520149933842779762219346210568308379316453043888667438689323485 := rfl
  have hBridge23 : ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH2) = N3.frac (9354215421260826491899919075804071875303025214616615964108602796753928442289811092662309279800032) (4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 + (9354215421260826491899919075804071875303025214616615964108602796753928442289811092662309279800032 : Int) * 3) * (4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 : Int) = (1574478631799654967019192048030355909326428047298607764136987613727782840640207062893390614646413727 : Int) * 3 * 4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH2)) = N3.frac (1574478631799654967019192048030355909326428047298607764136987613727782840640207062893390614646413727) (4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1574478631799654967019192048030355909326428047298607764136987613727782840640207062893390614646413727 : Int) * 4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 = (1574478631799654967019192048030355909326428047298607764136987613727782840640207062893390614646413727 : Int) * 4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH2)) = q11EdgeS001G030082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P07LogY ^ 2) 1 4 q11EdgeS001G030082P07LogH2 q11EdgeS001G030082P07LogH1 q11EdgeS001G030082P07LogH2_exact hBridge32
theorem q11EdgeS001G030082P07LogH0_exact : hsum (q11EdgeS001G030082P07LogY ^ 2) 0 6 = q11EdgeS001G030082P07LogH0 := by
  have hBridge1 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt2 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge6 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge8 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P07LogH0 = N3.frac (18845830900911176527741962978295532923245046030846624029289673359084573797430826569803969590677353120185465022806436389388892) (18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P07LogH1 = N3.frac (1574478631799654967019192048030355909326428047298607764136987613727782840640207062893390614646413727) (4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085) := rfl
  have hInt19 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39567024426998946678241 : Int) * (1574478631799654967019192048030355909326428047298607764136987613727782840640207062893390614646413727 : Int) * (18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 : Int) = (62297434484204828617618296016315795759467785517150117009004075981835252355252268215071838586977584814325415977330034614207 : Int) * 4000434570326569423816161 * 4695373249135182421581876386863655512353375066251973444518637032793086736593751755402184916099841085 := rfl
  have hBridge23 : ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH1) = N3.frac (62297434484204828617618296016315795759467785517150117009004075981835252355252268215071838586977584814325415977330034614207) (18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 + (62297434484204828617618296016315795759467785517150117009004075981835252355252268215071838586977584814325415977330034614207 : Int) * 1) * (18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 : Int) = (18845830900911176527741962978295532923245046030846624029289673359084573797430826569803969590677353120185465022806436389388892 : Int) * 1 * 18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH1)) = N3.frac (18845830900911176527741962978295532923245046030846624029289673359084573797430826569803969590677353120185465022806436389388892) (18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18845830900911176527741962978295532923245046030846624029289673359084573797430826569803969590677353120185465022806436389388892 : Int) * 18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 = (18845830900911176527741962978295532923245046030846624029289673359084573797430826569803969590677353120185465022806436389388892 : Int) * 18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P07LogY ^ 2) * q11EdgeS001G030082P07LogH1)) = q11EdgeS001G030082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P07LogY ^ 2) 0 5 q11EdgeS001G030082P07LogH1 q11EdgeS001G030082P07LogH0 q11EdgeS001G030082P07LogH1_exact hBridge32
theorem q11EdgeS001G030082P07LogP0_exact : (q11EdgeS001G030082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P07LogP0 := by
  have hBridge1 : q11EdgeS001G030082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082P07LogP1_exact : (q11EdgeS001G030082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P07LogP1 := by
  have hBridge1 : q11EdgeS001G030082P07LogP1 = N3.frac (39567024426998946678241) (4000434570326569423816161) := rfl
  have hBridge2 : q11EdgeS001G030082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt4 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge8 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge10 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39567024426998946678241 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 1 * 4000434570326569423816161 := rfl
  have hBridge15 : (q11EdgeS001G030082P07LogP0 * (q11EdgeS001G030082P07LogY ^ 2)) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39567024426998946678241 : Int) * 4000434570326569423816161 = (39567024426998946678241 : Int) * 4000434570326569423816161 := rfl
  have hBridge19 : (q11EdgeS001G030082P07LogP0 * (q11EdgeS001G030082P07LogY ^ 2)) = q11EdgeS001G030082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P07LogY ^ 2) 0 q11EdgeS001G030082P07LogP0 q11EdgeS001G030082P07LogP1 q11EdgeS001G030082P07LogP0_exact hBridge19
theorem q11EdgeS001G030082P07LogP2_exact : (q11EdgeS001G030082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P07LogP2 := by
  have hBridge1 : q11EdgeS001G030082P07LogP2 = N3.frac (1565549422006731324713464313895300727982854081) (16003476751463924125184951166743159383356324777921) := rfl
  have hBridge2 : q11EdgeS001G030082P07LogP1 = N3.frac (39567024426998946678241) (4000434570326569423816161) := rfl
  have hBridge3 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt4 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge8 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge10 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge9.trans hBridge8
  have hInt11 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16003476751463924125184951166743159383356324777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39567024426998946678241 : Int) * (39567024426998946678241 : Int) * (16003476751463924125184951166743159383356324777921 : Int) = (1565549422006731324713464313895300727982854081 : Int) * 4000434570326569423816161 * 4000434570326569423816161 := rfl
  have hBridge15 : (q11EdgeS001G030082P07LogP1 * (q11EdgeS001G030082P07LogY ^ 2)) = N3.frac (1565549422006731324713464313895300727982854081) (16003476751463924125184951166743159383356324777921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16003476751463924125184951166743159383356324777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16003476751463924125184951166743159383356324777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1565549422006731324713464313895300727982854081 : Int) * 16003476751463924125184951166743159383356324777921 = (1565549422006731324713464313895300727982854081 : Int) * 16003476751463924125184951166743159383356324777921 := rfl
  have hBridge19 : (q11EdgeS001G030082P07LogP1 * (q11EdgeS001G030082P07LogY ^ 2)) = q11EdgeS001G030082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P07LogY ^ 2) 1 q11EdgeS001G030082P07LogP1 q11EdgeS001G030082P07LogP2 q11EdgeS001G030082P07LogP1_exact hBridge19
theorem q11EdgeS001G030082P07LogP3_exact : (q11EdgeS001G030082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P07LogP3 := by
  have hBridge1 : q11EdgeS001G030082P07LogP3 = N3.frac (61944132222214420656092721720139371838206373933799003706617560751521) (64020861641973826360027787987030146156940089547962715620575745496655781281) := rfl
  have hBridge2 : q11EdgeS001G030082P07LogP2 = N3.frac (1565549422006731324713464313895300727982854081) (16003476751463924125184951166743159383356324777921) := rfl
  have hBridge3 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt4 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge8 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge10 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge9.trans hBridge8
  have hInt11 : (16003476751463924125184951166743159383356324777921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64020861641973826360027787987030146156940089547962715620575745496655781281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1565549422006731324713464313895300727982854081 : Int) * (39567024426998946678241 : Int) * (64020861641973826360027787987030146156940089547962715620575745496655781281 : Int) = (61944132222214420656092721720139371838206373933799003706617560751521 : Int) * 16003476751463924125184951166743159383356324777921 * 4000434570326569423816161 := rfl
  have hBridge15 : (q11EdgeS001G030082P07LogP2 * (q11EdgeS001G030082P07LogY ^ 2)) = N3.frac (61944132222214420656092721720139371838206373933799003706617560751521) (64020861641973826360027787987030146156940089547962715620575745496655781281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64020861641973826360027787987030146156940089547962715620575745496655781281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64020861641973826360027787987030146156940089547962715620575745496655781281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61944132222214420656092721720139371838206373933799003706617560751521 : Int) * 64020861641973826360027787987030146156940089547962715620575745496655781281 = (61944132222214420656092721720139371838206373933799003706617560751521 : Int) * 64020861641973826360027787987030146156940089547962715620575745496655781281 := rfl
  have hBridge19 : (q11EdgeS001G030082P07LogP2 * (q11EdgeS001G030082P07LogY ^ 2)) = q11EdgeS001G030082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P07LogY ^ 2) 2 q11EdgeS001G030082P07LogP2 q11EdgeS001G030082P07LogP3 q11EdgeS001G030082P07LogP2_exact hBridge19
theorem q11EdgeS001G030082P07LogP4_exact : (q11EdgeS001G030082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P07LogP4 := by
  have hBridge1 : q11EdgeS001G030082P07LogP4 = N3.frac (2450944992745610527028962055205227341847038134596851485966803606886451182474435918538354561) (256111268134646313904465984738017573401093185431925824246471110879622912905113732112846449969082241) := rfl
  have hBridge2 : q11EdgeS001G030082P07LogP3 = N3.frac (61944132222214420656092721720139371838206373933799003706617560751521) (64020861641973826360027787987030146156940089547962715620575745496655781281) := rfl
  have hBridge3 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt4 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge8 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge10 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge9.trans hBridge8
  have hInt11 : (64020861641973826360027787987030146156940089547962715620575745496655781281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (256111268134646313904465984738017573401093185431925824246471110879622912905113732112846449969082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61944132222214420656092721720139371838206373933799003706617560751521 : Int) * (39567024426998946678241 : Int) * (256111268134646313904465984738017573401093185431925824246471110879622912905113732112846449969082241 : Int) = (2450944992745610527028962055205227341847038134596851485966803606886451182474435918538354561 : Int) * 64020861641973826360027787987030146156940089547962715620575745496655781281 * 4000434570326569423816161 := rfl
  have hBridge15 : (q11EdgeS001G030082P07LogP3 * (q11EdgeS001G030082P07LogY ^ 2)) = N3.frac (2450944992745610527028962055205227341847038134596851485966803606886451182474435918538354561) (256111268134646313904465984738017573401093185431925824246471110879622912905113732112846449969082241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (256111268134646313904465984738017573401093185431925824246471110879622912905113732112846449969082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (256111268134646313904465984738017573401093185431925824246471110879622912905113732112846449969082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2450944992745610527028962055205227341847038134596851485966803606886451182474435918538354561 : Int) * 256111268134646313904465984738017573401093185431925824246471110879622912905113732112846449969082241 = (2450944992745610527028962055205227341847038134596851485966803606886451182474435918538354561 : Int) * 256111268134646313904465984738017573401093185431925824246471110879622912905113732112846449969082241 := rfl
  have hBridge19 : (q11EdgeS001G030082P07LogP3 * (q11EdgeS001G030082P07LogY ^ 2)) = q11EdgeS001G030082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P07LogY ^ 2) 3 q11EdgeS001G030082P07LogP3 q11EdgeS001G030082P07LogP4 q11EdgeS001G030082P07LogP3_exact hBridge19
theorem q11EdgeS001G030082P07LogP5_exact : (q11EdgeS001G030082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P07LogP5 := by
  have hBridge1 : q11EdgeS001G030082P07LogP5 = N3.frac (96976600397196327886292314326041493669594104144024427326022892390424859034918227110580465448659613946664841807201) (1024556370896016638134055164487957297862849722472516758851672869987422102458667689177576241023111392838425796736133073896801) := rfl
  have hBridge2 : q11EdgeS001G030082P07LogP4 = N3.frac (2450944992745610527028962055205227341847038134596851485966803606886451182474435918538354561) (256111268134646313904465984738017573401093185431925824246471110879622912905113732112846449969082241) := rfl
  have hBridge3 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt4 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge8 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge10 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge9.trans hBridge8
  have hInt11 : (256111268134646313904465984738017573401093185431925824246471110879622912905113732112846449969082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1024556370896016638134055164487957297862849722472516758851672869987422102458667689177576241023111392838425796736133073896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2450944992745610527028962055205227341847038134596851485966803606886451182474435918538354561 : Int) * (39567024426998946678241 : Int) * (1024556370896016638134055164487957297862849722472516758851672869987422102458667689177576241023111392838425796736133073896801 : Int) = (96976600397196327886292314326041493669594104144024427326022892390424859034918227110580465448659613946664841807201 : Int) * 256111268134646313904465984738017573401093185431925824246471110879622912905113732112846449969082241 * 4000434570326569423816161 := rfl
  have hBridge15 : (q11EdgeS001G030082P07LogP4 * (q11EdgeS001G030082P07LogY ^ 2)) = N3.frac (96976600397196327886292314326041493669594104144024427326022892390424859034918227110580465448659613946664841807201) (1024556370896016638134055164487957297862849722472516758851672869987422102458667689177576241023111392838425796736133073896801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1024556370896016638134055164487957297862849722472516758851672869987422102458667689177576241023111392838425796736133073896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1024556370896016638134055164487957297862849722472516758851672869987422102458667689177576241023111392838425796736133073896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96976600397196327886292314326041493669594104144024427326022892390424859034918227110580465448659613946664841807201 : Int) * 1024556370896016638134055164487957297862849722472516758851672869987422102458667689177576241023111392838425796736133073896801 = (96976600397196327886292314326041493669594104144024427326022892390424859034918227110580465448659613946664841807201 : Int) * 1024556370896016638134055164487957297862849722472516758851672869987422102458667689177576241023111392838425796736133073896801 := rfl
  have hBridge19 : (q11EdgeS001G030082P07LogP4 * (q11EdgeS001G030082P07LogY ^ 2)) = q11EdgeS001G030082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P07LogY ^ 2) 4 q11EdgeS001G030082P07LogP4 q11EdgeS001G030082P07LogP5 q11EdgeS001G030082P07LogP4_exact hBridge19
theorem q11EdgeS001G030082P07LogP6_exact : (q11EdgeS001G030082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P07LogP6 := by
  have hBridge1 : q11EdgeS001G030082P07LogP6 = N3.frac (3837075516763182860228317064466088292067881698916177397866841062974002804243154188004594919446743181332700250098858229555471182303813441) (4098670725380755618197343673045362750167462050809327600199186875067711546015422854427169262567740082307975201316654579095964030694223769840510000961) := rfl
  have hBridge2 : q11EdgeS001G030082P07LogP5 = N3.frac (96976600397196327886292314326041493669594104144024427326022892390424859034918227110580465448659613946664841807201) (1024556370896016638134055164487957297862849722472516758851672869987422102458667689177576241023111392838425796736133073896801) := rfl
  have hBridge3 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hInt4 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge8 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge10 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge9.trans hBridge8
  have hInt11 : (1024556370896016638134055164487957297862849722472516758851672869987422102458667689177576241023111392838425796736133073896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4098670725380755618197343673045362750167462050809327600199186875067711546015422854427169262567740082307975201316654579095964030694223769840510000961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96976600397196327886292314326041493669594104144024427326022892390424859034918227110580465448659613946664841807201 : Int) * (39567024426998946678241 : Int) * (4098670725380755618197343673045362750167462050809327600199186875067711546015422854427169262567740082307975201316654579095964030694223769840510000961 : Int) = (3837075516763182860228317064466088292067881698916177397866841062974002804243154188004594919446743181332700250098858229555471182303813441 : Int) * 1024556370896016638134055164487957297862849722472516758851672869987422102458667689177576241023111392838425796736133073896801 * 4000434570326569423816161 := rfl
  have hBridge15 : (q11EdgeS001G030082P07LogP5 * (q11EdgeS001G030082P07LogY ^ 2)) = N3.frac (3837075516763182860228317064466088292067881698916177397866841062974002804243154188004594919446743181332700250098858229555471182303813441) (4098670725380755618197343673045362750167462050809327600199186875067711546015422854427169262567740082307975201316654579095964030694223769840510000961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4098670725380755618197343673045362750167462050809327600199186875067711546015422854427169262567740082307975201316654579095964030694223769840510000961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4098670725380755618197343673045362750167462050809327600199186875067711546015422854427169262567740082307975201316654579095964030694223769840510000961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3837075516763182860228317064466088292067881698916177397866841062974002804243154188004594919446743181332700250098858229555471182303813441 : Int) * 4098670725380755618197343673045362750167462050809327600199186875067711546015422854427169262567740082307975201316654579095964030694223769840510000961 = (3837075516763182860228317064466088292067881698916177397866841062974002804243154188004594919446743181332700250098858229555471182303813441 : Int) * 4098670725380755618197343673045362750167462050809327600199186875067711546015422854427169262567740082307975201316654579095964030694223769840510000961 := rfl
  have hBridge19 : (q11EdgeS001G030082P07LogP5 * (q11EdgeS001G030082P07LogY ^ 2)) = q11EdgeS001G030082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P07LogY ^ 2) 5 q11EdgeS001G030082P07LogP5 q11EdgeS001G030082P07LogP6 q11EdgeS001G030082P07LogP5_exact hBridge19
def q11EdgeS001G030082P07LogPositive : QI := ⟨((542701000961 : Rat) / 1099511627776), ((542701000963 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082P07LogPositive_exact : logPos q11EdgeS001G030082P07LogArgument q11EdgeS001G030082P07LogK = q11EdgeS001G030082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082P07LogArgument q11EdgeS001G030082P07LogK q11EdgeS001G030082P07LogDown q11EdgeS001G030082P07LogUp q11EdgeS001G030082P07LogY q11EdgeS001G030082P07LogH0 q11EdgeS001G030082P07LogP6 q11EdgeS001G030082P07LogPositive
    q11EdgeS001G030082P07LogDown_exact q11EdgeS001G030082P07LogUp_exact q11EdgeS001G030082P07LogY_exact q11EdgeS001G030082P07LogH0_exact q11EdgeS001G030082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P07LogDown = N3.frac (900597011855) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082P07LogUp = N3.frac (56287313241) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G030082P07LogY = N3.frac (-198914615921) (2000108639631) := rfl
  have hBridge7 : q11EdgeS001G030082P07LogH0 = N3.frac (18845830900911176527741962978295532923245046030846624029289673359084573797430826569803969590677353120185465022806436389388892) (18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685) := rfl
  have hBridge8 : q11EdgeS001G030082P07LogP6 = N3.frac (3837075516763182860228317064466088292067881698916177397866841062974002804243154188004594919446743181332700250098858229555471182303813441) (4098670725380755618197343673045362750167462050809327600199186875067711546015422854427169262567740082307975201316654579095964030694223769840510000961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (900597011855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900597011854 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2000108639631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2000108639630 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-198914615921 : Int) * 1 < (0 : Int) * 2000108639631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198914615920 rfl
  have hBridge16 : q11EdgeS001G030082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G030082P07LogY) = N3.frac (198914615921) (2000108639631) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-198914615921) (2000108639631))
  have hInt18 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-198914615921 : Int) * (18845830900911176527741962978295532923245046030846624029289673359084573797430826569803969590677353120185465022806436389388892 : Int) * (37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235 : Int) = (-3748711215366860087952022967222257190657298704191821737245644830673853913071933323698118507390749278134582727298321799922009452083749532 : Int) * 2000108639631 * 18783533466426971699124344682279217127485578245329473912280669283102738545075574301588897752090375535371139606829106354774685 := rfl
  have hBridge22 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogH0) = N3.frac (-3748711215366860087952022967222257190657298704191821737245644830673853913071933323698118507390749278134582727298321799922009452083749532) (37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3748711215366860087952022967222257190657298704191821737245644830673853913071933323698118507390749278134582727298321799922009452083749532 : Int) * (37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235 : Int) = (-7497422430733720175904045934444514381314597408383643474491289661347707826143866647396237014781498556269165454596643599844018904167499064 : Int) * 1 * 37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogH0)) = N3.frac (-7497422430733720175904045934444514381314597408383643474491289661347707826143866647396237014781498556269165454596643599844018904167499064) (37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4098670725380755618197343673045362750167462050809327600199186875067711546015422854427169262567740082307975201316654579095964030694223769840510000961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8197786728836707104019549482392545333190363439884061629000217505324030491313219263913552459520540066010996250687537350259555507234331432825206903857356212685391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198914615921 : Int) * (3837075516763182860228317064466088292067881698916177397866841062974002804243154188004594919446743181332700250098858229555471182303813441 : Int) * (8197786728836707104019549482392545333190363439884061629000217505324030491313219263913552459520540066010996250687537350259555507234331432825206903857356212685391 : Int) = (763250402676821115755805915246482149545957558999976389070183894743025141814003964400516623784936853729119727166235027012656600792146822550152394161 : Int) * 2000108639631 * 4098670725380755618197343673045362750167462050809327600199186875067711546015422854427169262567740082307975201316654579095964030694223769840510000961 := rfl
  have hBridge32 : ((-q11EdgeS001G030082P07LogY) * q11EdgeS001G030082P07LogP6) = N3.frac (763250402676821115755805915246482149545957558999976389070183894743025141814003964400516623784936853729119727166235027012656600792146822550152394161) (8197786728836707104019549482392545333190363439884061629000217505324030491313219263913552459520540066010996250687537350259555507234331432825206903857356212685391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2000108639631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-198914615921 : Int) * (-198914615921 : Int) * (4000434570326569423816161 : Int) = (39567024426998946678241 : Int) * 2000108639631 * 2000108639631 := rfl
  have hBridge37 : (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) = N3.frac (39567024426998946678241) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G030082P07LogY ^ 2) = (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogY) := pow_two q11EdgeS001G030082P07LogY
  have hBridge39 : (q11EdgeS001G030082P07LogY ^ 2) = N3.frac (39567024426998946678241) (4000434570326569423816161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4000434570326569423816161 - (39567024426998946678241 : Int) * 1) * (4000434570326569423816161 : Int) = (3960867545899570477137920 : Int) * 1 * 4000434570326569423816161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G030082P07LogY ^ 2)) = N3.frac (3960867545899570477137920) (4000434570326569423816161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8197786728836707104019549482392545333190363439884061629000217505324030491313219263913552459520540066010996250687537350259555507234331432825206903857356212685391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4000434570326569423816161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8116705030824900607464327181976241802043114832110473831751209826367199264135987892425110464785156946717357292274798860961247623472102352102930035777375588843520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3960867545899570477137920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (763250402676821115755805915246482149545957558999976389070183894743025141814003964400516623784936853729119727166235027012656600792146822550152394161 : Int) * 4000434570326569423816161 * (8116705030824900607464327181976241802043114832110473831751209826367199264135987892425110464785156946717357292274798860961247623472102352102930035777375588843520 : Int) = (763250402676821115755805915246482149545957558999976389070183894743025141814003964400516623784936853729119727166235027012656600792146822550152394161 : Int) * 8197786728836707104019549482392545333190363439884061629000217505324030491313219263913552459520540066010996250687537350259555507234331432825206903857356212685391 * (3960867545899570477137920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G030082P07LogY) * q11EdgeS001G030082P07LogP6) / ((1 : Rat) - (q11EdgeS001G030082P07LogY ^ 2))) = N3.frac (763250402676821115755805915246482149545957558999976389070183894743025141814003964400516623784936853729119727166235027012656600792146822550152394161) (8116705030824900607464327181976241802043114832110473831751209826367199264135987892425110464785156946717357292274798860961247623472102352102930035777375588843520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8116705030824900607464327181976241802043114832110473831751209826367199264135987892425110464785156946717357292274798860961247623472102352102930035777375588843520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4058352515412450303732163590988120901021557416055236915875604913183599632067993946212555232392578473358678646137399430480623811736051176051465017888687794421760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (763250402676821115755805915246482149545957558999976389070183894743025141814003964400516623784936853729119727166235027012656600792146822550152394161 : Int) * (4058352515412450303732163590988120901021557416055236915875604913183599632067993946212555232392578473358678646137399430480623811736051176051465017888687794421760 : Int) = (763250402676821115755805915246482149545957558999976389070183894743025141814003964400516623784936853729119727166235027012656600792146822550152394161 : Int) * 1 * 8116705030824900607464327181976241802043114832110473831751209826367199264135987892425110464785156946717357292274798860961247623472102352102930035777375588843520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G030082P07LogY) * q11EdgeS001G030082P07LogP6) / ((1 : Rat) - (q11EdgeS001G030082P07LogY ^ 2)))) = N3.frac (763250402676821115755805915246482149545957558999976389070183894743025141814003964400516623784936853729119727166235027012656600792146822550152394161) (4058352515412450303732163590988120901021557416055236915875604913183599632067993946212555232392578473358678646137399430480623811736051176051465017888687794421760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G030082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G030082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G030082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G030082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((56287313241 : Int) * 1099511627776 - (900597011855 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G030082P07LogUp - q11EdgeS001G030082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900597011855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (900597011855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (900597011855 : Int) = (1 : Int) * 1099511627776 * (900597011855 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G030082P07LogUp - q11EdgeS001G030082P07LogDown) / q11EdgeS001G030082P07LogDown) = N3.frac (1) (900597011855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4058352515412450303732163590988120901021557416055236915875604913183599632067993946212555232392578473358678646137399430480623811736051176051465017888687794421760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8928375533907390668210759900173865982247426315321521214926330809003919190549586681667621511263672641389093021502278747057372385819312587313223039355113147727872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7497422430733720175904045934444514381314597408383643474491289661347707826143866647396237014781498556269165454596643599844018904167499064 : Int) * 4058352515412450303732163590988120901021557416055236915875604913183599632067993946212555232392578473358678646137399430480623811736051176051465017888687794421760 - (763250402676821115755805915246482149545957558999976389070183894743025141814003964400516623784936853729119727166235027012656600792146822550152394161 : Int) * 37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235) * (8928375533907390668210759900173865982247426315321521214926330809003919190549586681667621511263672641389093021502278747057372385819312587313223039355113147727872 : Int) = (-1781777831029238910196071198226650521635957772144141349519227858380145350751713169307610468780487660095836748046016792788858278964957599497239086299349235201567 : Int) * 37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235 * 4058352515412450303732163590988120901021557416055236915875604913183599632067993946212555232392578473358678646137399430480623811736051176051465017888687794421760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P07LogY) * q11EdgeS001G030082P07LogP6) / ((1 : Rat) - (q11EdgeS001G030082P07LogY ^ 2))))) = N3.frac (-1781777831029238910196071198226650521635957772144141349519227858380145350751713169307610468780487660095836748046016792788858278964957599497239086299349235201567) (8928375533907390668210759900173865982247426315321521214926330809003919190549586681667621511263672641389093021502278747057372385819312587313223039355113147727872) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G030082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8928375533907390668210759900173865982247426315321521214926330809003919190549586681667621511263672641389093021502278747057372385819312587313223039355113147727872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4257381216958709081750278425299580565570557744656334502661862759115180583262246456941424136764370270437761793852939008263288681897789281517611999204212736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1781777831029238910196071198226650521635957772144141349519227858380145350751713169307610468780487660095836748046016792788858278964957599497239086299349235201567 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8928375533907390668210759900173865982247426315321521214926330809003919190549586681667621511263672641389093021502278747057372385819312587313223039355113147727872) * (4257381216958709081750278425299580565570557744656334502661862759115180583262246456941424136764370270437761793852939008263288681897789281517611999204212736000000000000000000000 : Int) = (2101373909606487900522937352643164888252414350559896293211817576484248117844493365275293147948791444969724030695142963849058912118527588255887856434832556340295259402507838037 : Int) * 8928375533907390668210759900173865982247426315321521214926330809003919190549586681667621511263672641389093021502278747057372385819312587313223039355113147727872 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P07LogY) * q11EdgeS001G030082P07LogP6) / ((1 : Rat) - (q11EdgeS001G030082P07LogY ^ 2))))) + ((q11EdgeS001G030082P07LogK : Rat) * L2.lo)) = N3.frac (2101373909606487900522937352643164888252414350559896293211817576484248117844493365275293147948791444969724030695142963849058912118527588255887856434832556340295259402507838037) (4257381216958709081750278425299580565570557744656334502661862759115180583262246456941424136764370270437761793852939008263288681897789281517611999204212736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4058352515412450303732163590988120901021557416055236915875604913183599632067993946212555232392578473358678646137399430480623811736051176051465017888687794421760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (44641877669536953341053799500869329911237131576607606074631654045019595952747933408338107556318363206945465107511393735286861929096562936566115196775565738639360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7497422430733720175904045934444514381314597408383643474491289661347707826143866647396237014781498556269165454596643599844018904167499064 : Int) * 4058352515412450303732163590988120901021557416055236915875604913183599632067993946212555232392578473358678646137399430480623811736051176051465017888687794421760 + (763250402676821115755805915246482149545957558999976389070183894743025141814003964400516623784936853729119727166235027012656600792146822550152394161 : Int) * 37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235) * (44641877669536953341053799500869329911237131576607606074631654045019595952747933408338107556318363206945465107511393735286861929096562936566115196775565738639360 : Int) = (-8908889155129403042121465926586624878044366253430695681298139811341182708074219293418144256685626934755915129448043329946634224230509552268768201400642823336293 : Int) * 37569107568998612175342529676387833881358855403837342046080592864484826406201775090437033204746234898619093361713148108743812476866541235 * 4058352515412450303732163590988120901021557416055236915875604913183599632067993946212555232392578473358678646137399430480623811736051176051465017888687794421760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P07LogY) * q11EdgeS001G030082P07LogP6) / ((1 : Rat) - (q11EdgeS001G030082P07LogY ^ 2))))) = N3.frac (-8908889155129403042121465926586624878044366253430695681298139811341182708074219293418144256685626934755915129448043329946634224230509552268768201400642823336293) (44641877669536953341053799500869329911237131576607606074631654045019595952747933408338107556318363206945465107511393735286861929096562936566115196775565738639360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (44641877669536953341053799500869329911237131576607606074631654045019595952747933408338107556318363206945465107511393735286861929096562936566115196775565738639360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900597011855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (44641877669536953341053799500869329911237131576607606074631654045019595952747933408338107556318363206945465107511393735286861929096562936566115196775565738639360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8908889155129403042121465926586624878044366253430695681298139811341182708074219293418144256685626934755915129448043329946634224230509552268768201400642823336293 : Int) * 900597011855 + (1 : Int) * 44641877669536953341053799500869329911237131576607606074631654045019595952747933408338107556318363206945465107511393735286861929096562936566115196775565738639360) * (44641877669536953341053799500869329911237131576607606074631654045019595952747933408338107556318363206945465107511393735286861929096562936566115196775565738639360 : Int) = (-8908889155079833837380728359017989921482550124939365010296701319593399477200643882944301414392202448367695895901177804734557576910878010130759046483995772924261 : Int) * 44641877669536953341053799500869329911237131576607606074631654045019595952747933408338107556318363206945465107511393735286861929096562936566115196775565738639360 * 900597011855 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P07LogY) * q11EdgeS001G030082P07LogP6) / ((1 : Rat) - (q11EdgeS001G030082P07LogY ^ 2))))) + ((q11EdgeS001G030082P07LogUp - q11EdgeS001G030082P07LogDown) / q11EdgeS001G030082P07LogDown)) = N3.frac (-8908889155079833837380728359017989921482550124939365010296701319593399477200643882944301414392202448367695895901177804734557576910878010130759046483995772924261) (44641877669536953341053799500869329911237131576607606074631654045019595952747933408338107556318363206945465107511393735286861929096562936566115196775565738639360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G030082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (44641877669536953341053799500869329911237131576607606074631654045019595952747933408338107556318363206945465107511393735286861929096562936566115196775565738639360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4257381216958709081750278425299580565570557744656334502661862759115180583262246456941424136764370270437761793852939008263288681897789281517611999204212736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8908889155079833837380728359017989921482550124939365010296701319593399477200643882944301414392202448367695895901177804734557576910878010130759046483995772924261 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 44641877669536953341053799500869329911237131576607606074631654045019595952747933408338107556318363206945465107511393735286861929096562936566115196775565738639360) * (4257381216958709081750278425299580565570557744656334502661862759115180583262246456941424136764370270437761793852939008263288681897789281517611999204212736000000000000000000000 : Int) = (2101373909612816551345030315841330747478478320675768778106634461849155848198092304945738640260553662064128818892204933836611486564387629024580182688899687956901029055520644523 : Int) * 44641877669536953341053799500869329911237131576607606074631654045019595952747933408338107556318363206945465107511393735286861929096562936566115196775565738639360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P07LogY) * q11EdgeS001G030082P07LogP6) / ((1 : Rat) - (q11EdgeS001G030082P07LogY ^ 2))))) + ((q11EdgeS001G030082P07LogUp - q11EdgeS001G030082P07LogDown) / q11EdgeS001G030082P07LogDown)) + ((q11EdgeS001G030082P07LogK : Rat) * L2.hi)) = N3.frac (2101373909612816551345030315841330747478478320675768778106634461849155848198092304945738640260553662064128818892204933836611486564387629024580182688899687956901029055520644523) (4257381216958709081750278425299580565570557744656334502661862759115180583262246456941424136764370270437761793852939008263288681897789281517611999204212736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4257381216958709081750278425299580565570557744656334502661862759115180583262246456941424136764370270437761793852939008263288681897789281517611999204212736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542701000961 : Int) * 4257381216958709081750278425299580565570557744656334502661862759115180583262246456941424136764370270437761793852939008263288681897789281517611999204212736000000000000000000000 ≤ (2101373909606487900522937352643164888252414350559896293211817576484248117844493365275293147948791444969724030695142963849058912118527588255887856434832556340295259402507838037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1394868242146330979033123134177060450090086791241084387145298047970217548283057889885771583200802850647492382542468933529437038929708726223552812532830750107562176660438515712 rfl
  have hInt115 : (2101373909606487900522937352643164888252414350559896293211817576484248117844493365275293147948791444969724030695142963849058912118527588255887856434832556340295259402507838037 : Int) * 1099511627776 < ((542701000961 : Int)+1) * 4257381216958709081750278425299580565570557744656334502661862759115180583262246456941424136764370270437761793852939008263288681897789281517611999204212736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2862512974812378102717155291122520115480470953415250115516564711144963034979188567055652553563567419790269411310470074733851642968080555294059186671381985892437823339561484287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P07LogY) * q11EdgeS001G030082P07LogP6) / ((1 : Rat) - (q11EdgeS001G030082P07LogY ^ 2))))) + ((q11EdgeS001G030082P07LogK : Rat) * L2.lo))) = N3.frac (542701000961) 1099511627776 := root129_rdn_cert (542701000961 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4257381216958709081750278425299580565570557744656334502661862759115180583262246456941424136764370270437761793852939008263288681897789281517611999204212736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542701000963 : Int)-1) * 4257381216958709081750278425299580565570557744656334502661862759115180583262246456941424136764370270437761793852939008263288681897789281517611999204212736000000000000000000000 < (2101373909612816551345030315841330747478478320675768778106634461849155848198092304945738640260553662064128818892204933836611486564387629024580182688899687956901029055520644523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4095912192212976446493451444156743232127504247734835657503525637986291181939955683731716034960134312609849470448719512613142966890541383235353237482062157364975738656389070847 rfl
  have hInt119 : (2101373909612816551345030315841330747478478320675768778106634461849155848198092304945738640260553662064128818892204933836611486564387629024580182688899687956901029055520644523 : Int) * 1099511627776 ≤ (542701000963 : Int) * 4257381216958709081750278425299580565570557744656334502661862759115180583262246456941424136764370270437761793852939008263288681897789281517611999204212736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161469024745732635256826981142837333443053496921498845158337121128889401322290773209708101804235957827912323404219495650145715007247898282258761722150578635024261343610929152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P07LogY) * q11EdgeS001G030082P07LogP6) / ((1 : Rat) - (q11EdgeS001G030082P07LogY ^ 2))))) + ((q11EdgeS001G030082P07LogUp - q11EdgeS001G030082P07LogDown) / q11EdgeS001G030082P07LogDown)) + ((q11EdgeS001G030082P07LogK : Rat) * L2.hi))) = N3.frac (542701000963) 1099511627776 := root129_rup_cert (542701000963 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G030082P07LogPositive.lo = N3.frac (542701000961) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G030082P07LogPositive.hi = N3.frac (542701000963) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542701000961 : Int) * 1099511627776 = (542701000961 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P07LogY) * q11EdgeS001G030082P07LogP6) / ((1 : Rat) - (q11EdgeS001G030082P07LogY ^ 2))))) + ((q11EdgeS001G030082P07LogK : Rat) * L2.lo))) = q11EdgeS001G030082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542701000963 : Int) * 1099511627776 = (542701000963 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G030082P07LogY * q11EdgeS001G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P07LogY) * q11EdgeS001G030082P07LogP6) / ((1 : Rat) - (q11EdgeS001G030082P07LogY ^ 2))))) + ((q11EdgeS001G030082P07LogUp - q11EdgeS001G030082P07LogDown) / q11EdgeS001G030082P07LogDown)) + ((q11EdgeS001G030082P07LogK : Rat) * L2.hi))) = q11EdgeS001G030082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G030082P07LogValue : QI := ⟨((542701000961 : Rat) / 1099511627776), ((542701000963 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082P07LogValue_exact : logI q11EdgeS001G030082P07LogArgument = q11EdgeS001G030082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082P07LogArgument q11EdgeS001G030082P07LogK q11EdgeS001G030082P07LogPositive q11EdgeS001G030082P07LogValue q11EdgeS001G030082P07LogK_exact q11EdgeS001G030082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P07LogArgument = N3.frac (1029868009559351459785565143973418177689) (628667337710011288875118664175281640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (628667337710011288875118664175281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628667337710011288875118664175281640624 rfl
  have hInt7 : (0 : Int) * 628667337710011288875118664175281640625 < (1029868009559351459785565143973418177689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1029868009559351459785565143973418177688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P07LogPositive.lo = N3.frac (542701000961) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G030082P07LogPositive.hi = N3.frac (542701000963) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G030082P07LogValue.lo = N3.frac (542701000961) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G030082P07LogValue.hi = N3.frac (542701000963) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (542701000961 : Int) * 1099511627776 = (542701000961 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G030082P07LogPositive.lo = q11EdgeS001G030082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (542701000963 : Int) * 1099511627776 = (542701000963 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G030082P07LogPositive.hi = q11EdgeS001G030082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082P07AtanMagnitude : Rat := ((31941605023023239867 : Rat) / 3098689741250000000)
def q11EdgeS001G030082P07AtanReduced : Rat := ((3098689741250000000 : Rat) / 31941605023023239867)
def q11EdgeS001G030082P07AtanRatio : Rat := ((3098689741250000000 : Rat) / 31941605023023239867)
def q11EdgeS001G030082P07AtanDown : Rat := ((106664815337 : Rat) / 1099511627776)
def q11EdgeS001G030082P07AtanUp : Rat := ((53332407669 : Rat) / 549755813888)
def q11EdgeS001G030082P07AtanIndex : Nat := 0
theorem q11EdgeS001G030082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082P07AtanArgument = q11EdgeS001G030082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082P07AtanArgument = N3.frac (31941605023023239867) (3098689741250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3098689741250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3098689741249999999 rfl
  have hInt5 : (0 : Int) * 3098689741250000000 ≤ (31941605023023239867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31941605023023239867 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082P07AtanMagnitude = N3.frac (31941605023023239867) (3098689741250000000) := rfl
  have hInt8 : (3098689741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3098689741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31941605023023239867 : Int) * 3098689741250000000 = (31941605023023239867 : Int) * 3098689741250000000 := rfl
  have hBridge11 : q11EdgeS001G030082P07AtanArgument = q11EdgeS001G030082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082P07AtanMagnitude = q11EdgeS001G030082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G030082P07AtanMagnitude = N3.frac (31941605023023239867) (3098689741250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3098689741250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3098689741249999999 rfl
  have hInt5 : (1 : Int) * 3098689741250000000 < (31941605023023239867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28842915281773239866 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3098689741250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31941605023023239867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31941605023023239867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3098689741250000000 * (31941605023023239867 : Int) = (3098689741250000000 : Int) * 1 * (31941605023023239867 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082P07AtanMagnitude) = N3.frac (3098689741250000000) (31941605023023239867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082P07AtanReduced = N3.frac (3098689741250000000) (31941605023023239867) := rfl
  have hInt14 : (31941605023023239867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31941605023023239867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3098689741250000000 : Int) * 31941605023023239867 = (3098689741250000000 : Int) * 31941605023023239867 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082P07AtanMagnitude) = q11EdgeS001G030082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082P07AtanIndex_exact : atIdx q11EdgeS001G030082P07AtanReduced = q11EdgeS001G030082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G030082P07AtanReduced = N3.frac (3098689741250000000) (31941605023023239867) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31941605023023239867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31941605023023239866 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3098689741250000000 : Int) * 8 < (1 : Int) * 31941605023023239867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152087093023239866 rfl
  have hBridge13 : q11EdgeS001G030082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082P07AtanIndex]
theorem q11EdgeS001G030082P07AtanRatio_exact : (q11EdgeS001G030082P07AtanReduced - (q11EdgeS001G030082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082P07AtanReduced * ((q11EdgeS001G030082P07AtanIndex : Rat) / 4)) = q11EdgeS001G030082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G030082P07AtanReduced = N3.frac (3098689741250000000) (31941605023023239867) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31941605023023239867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31941605023023239867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3098689741250000000 : Int) * 1 - (0 : Int) * 31941605023023239867) * (31941605023023239867 : Int) = (3098689741250000000 : Int) * 31941605023023239867 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082P07AtanReduced - ((q11EdgeS001G030082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3098689741250000000) (31941605023023239867) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31941605023023239867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3098689741250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31941605023023239867 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082P07AtanReduced * ((q11EdgeS001G030082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082P07AtanReduced * ((q11EdgeS001G030082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31941605023023239867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31941605023023239867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3098689741250000000 : Int) * 1 * (31941605023023239867 : Int) = (3098689741250000000 : Int) * 31941605023023239867 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P07AtanReduced - ((q11EdgeS001G030082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P07AtanReduced * ((q11EdgeS001G030082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3098689741250000000) (31941605023023239867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082P07AtanRatio = N3.frac (3098689741250000000) (31941605023023239867) := rfl
  have hInt35 : (31941605023023239867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31941605023023239867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3098689741250000000 : Int) * 31941605023023239867 = (3098689741250000000 : Int) * 31941605023023239867 := rfl
  have hBridge38 : ((q11EdgeS001G030082P07AtanReduced - ((q11EdgeS001G030082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P07AtanReduced * ((q11EdgeS001G030082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082P07AtanDown_exact : rdn q11EdgeS001G030082P07AtanRatio = q11EdgeS001G030082P07AtanDown := by
  have hBridge1 : q11EdgeS001G030082P07AtanRatio = N3.frac (3098689741250000000) (31941605023023239867) := rfl
  have hInt2 : 0 < (31941605023023239867 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (106664815337 : Int) * 31941605023023239867 ≤ (3098689741250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26414239086988559821 rfl
  have hInt4 : (3098689741250000000 : Int) * 1099511627776 < ((106664815337 : Int)+1) * 31941605023023239867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5527365936034680045 rfl
  have hBridge5 : (rdn q11EdgeS001G030082P07AtanRatio) = N3.frac (106664815337) 1099511627776 := root129_rdn_cert (106664815337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106664815337 : Int) * 1099511627776 = (106664815337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082P07AtanRatio) = q11EdgeS001G030082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082P07AtanUp_exact : rup q11EdgeS001G030082P07AtanRatio = q11EdgeS001G030082P07AtanUp := by
  have hBridge1 : q11EdgeS001G030082P07AtanRatio = N3.frac (3098689741250000000) (31941605023023239867) := rfl
  have hInt2 : 0 < (31941605023023239867 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((106664815338 : Int)-1) * 31941605023023239867 < (3098689741250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26414239086988559820 rfl
  have hInt4 : (3098689741250000000 : Int) * 1099511627776 ≤ (106664815338 : Int) * 31941605023023239867 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5527365936034680046 rfl
  have hBridge5 : (rup q11EdgeS001G030082P07AtanRatio) = N3.frac (106664815338) 1099511627776 := root129_rup_cert (106664815338 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P07AtanUp = N3.frac (53332407669) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106664815338 : Int) * 549755813888 = (53332407669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082P07AtanRatio) = q11EdgeS001G030082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082P07AtanH0 : Rat := ((8919584522088835539967371644478203813528796580047302896827215285385836717988742218403433132941523330402497825364170701731413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G030082P07AtanH1 : Rat := ((2453227240148421250624544080993264431995145645399618398421018900751536355387136726265122246447845883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G030082P07AtanH2 : Rat := ((1216253908823078476273597082321472467762404178700463642948663741167123897013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G030082P07AtanH3 : Rat := ((143637727407165184383705549953897239696429955528479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G030082P07AtanH4 : Rat := ((13195787570283034127955815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G030082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P07AtanP1 : Rat := ((11377382830876310423569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G030082P07AtanP2 : Rat := ((129444840080319047234495855798995680190697761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G030082P07AtanP3 : Rat := ((1472743501075351611567317985736368964509208881153555247635569929009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G030082P07AtanP4 : Rat := ((16755966623419372442894666417785312347389901888977100830750099987957084485710596050413121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G030082P07AtanP5 : Rat := ((190639046976028072130241590180841410720401272045080843850877800064902381705018890357703428225001410540945248849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G030082P07AtanP6 : Rat := ((2168973419959684193456965840353088153308944611213072114926359356024403917284121549783949562741773886124265862131448055106505299722081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G030082P07AtanH6_exact : hsum (-q11EdgeS001G030082P07AtanDown ^ 2) 6 0 = q11EdgeS001G030082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge8 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (-11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082P07AtanH5_exact : hsum (-q11EdgeS001G030082P07AtanDown ^ 2) 5 1 = q11EdgeS001G030082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge8 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (-11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11377382830876310423569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH6)) = q11EdgeS001G030082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P07AtanDown ^ 2) 5 0 q11EdgeS001G030082P07AtanH6 q11EdgeS001G030082P07AtanH5 q11EdgeS001G030082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d68db6602018aa56 : q11EdgeS001G030082P07AtanH4 = N3.frac (13195787570283034127955815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanH4_exact : hsum (-q11EdgeS001G030082P07AtanDown ^ 2) 4 2 = q11EdgeS001G030082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge8 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (-11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P07AtanH4 = N3.frac (13195787570283034127955815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d68db6602018aa56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11377382830876310423569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11377382830876310423569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH5) = N3.frac (-11377382830876310423569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11377382830876310423569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13195787570283034127955815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH5)) = N3.frac (13195787570283034127955815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13195787570283034127955815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13195787570283034127955815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH5)) = q11EdgeS001G030082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P07AtanDown ^ 2) 4 1 q11EdgeS001G030082P07AtanH5 q11EdgeS001G030082P07AtanH4 q11EdgeS001G030082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_16b40e962a6d6042 : q11EdgeS001G030082P07AtanH3 = N3.frac (143637727407165184383705549953897239696429955528479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanH3_exact : hsum (-q11EdgeS001G030082P07AtanDown ^ 2) 3 3 = q11EdgeS001G030082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge8 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (-11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P07AtanH3 = N3.frac (143637727407165184383705549953897239696429955528479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16b40e962a6d6042
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P07AtanH4 = N3.frac (13195787570283034127955815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d68db6602018aa56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11377382830876310423569 : Int) * (13195787570283034127955815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-150133526942029216922749783573539892786766603735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH4) = N3.frac (-150133526942029216922749783573539892786766603735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-150133526942029216922749783573539892786766603735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143637727407165184383705549953897239696429955528479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH4)) = N3.frac (143637727407165184383705549953897239696429955528479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143637727407165184383705549953897239696429955528479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143637727407165184383705549953897239696429955528479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH4)) = q11EdgeS001G030082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P07AtanDown ^ 2) 3 2 q11EdgeS001G030082P07AtanH4 q11EdgeS001G030082P07AtanH3 q11EdgeS001G030082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b52ae45efca334cb : q11EdgeS001G030082P07AtanH2 = N3.frac (1216253908823078476273597082321472467762404178700463642948663741167123897013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanH2_exact : hsum (-q11EdgeS001G030082P07AtanDown ^ 2) 2 4 = q11EdgeS001G030082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge8 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (-11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P07AtanH2 = N3.frac (1216253908823078476273597082321472467762404178700463642948663741167123897013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b52ae45efca334cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P07AtanH3 = N3.frac (143637727407165184383705549953897239696429955528479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16b40e962a6d6042
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11377382830876310423569 : Int) * (143637727407165184383705549953897239696429955528479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1634221413668372825525617138674012741208432366868059005921871265732321551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH3) = N3.frac (-1634221413668372825525617138674012741208432366868059005921871265732321551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1634221413668372825525617138674012741208432366868059005921871265732321551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216253908823078476273597082321472467762404178700463642948663741167123897013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH3)) = N3.frac (1216253908823078476273597082321472467762404178700463642948663741167123897013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216253908823078476273597082321472467762404178700463642948663741167123897013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216253908823078476273597082321472467762404178700463642948663741167123897013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH3)) = q11EdgeS001G030082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P07AtanDown ^ 2) 2 3 q11EdgeS001G030082P07AtanH3 q11EdgeS001G030082P07AtanH2 q11EdgeS001G030082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d0d0d723ec9b14ae : q11EdgeS001G030082P07AtanH1 = N3.frac (2453227240148421250624544080993264431995145645399618398421018900751536355387136726265122246447845883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanH1_exact : hsum (-q11EdgeS001G030082P07AtanDown ^ 2) 1 5 = q11EdgeS001G030082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge8 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (-11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P07AtanH1 = N3.frac (2453227240148421250624544080993264431995145645399618398421018900751536355387136726265122246447845883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0d0d723ec9b14ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P07AtanH2 = N3.frac (1216253908823078476273597082321472467762404178700463642948663741167123897013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b52ae45efca334cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11377382830876310423569 : Int) * (1216253908823078476273597082321472467762404178700463642948663741167123897013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13837786340229894541705989632568260370978077922315550867814156283127427889503109011398963963899397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH2) = N3.frac (-13837786340229894541705989632568260370978077922315550867814156283127427889503109011398963963899397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13837786340229894541705989632568260370978077922315550867814156283127427889503109011398963963899397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453227240148421250624544080993264431995145645399618398421018900751536355387136726265122246447845883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH2)) = N3.frac (2453227240148421250624544080993264431995145645399618398421018900751536355387136726265122246447845883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453227240148421250624544080993264431995145645399618398421018900751536355387136726265122246447845883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453227240148421250624544080993264431995145645399618398421018900751536355387136726265122246447845883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH2)) = q11EdgeS001G030082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P07AtanDown ^ 2) 1 4 q11EdgeS001G030082P07AtanH2 q11EdgeS001G030082P07AtanH1 q11EdgeS001G030082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c711aa1c21d7211f : q11EdgeS001G030082P07AtanH0 = N3.frac (8919584522088835539967371644478203813528796580047302896827215285385836717988742218403433132941523330402497825364170701731413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanH0_exact : hsum (-q11EdgeS001G030082P07AtanDown ^ 2) 0 6 = q11EdgeS001G030082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge8 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (-11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P07AtanH0 = N3.frac (8919584522088835539967371644478203813528796580047302896827215285385836717988742218403433132941523330402497825364170701731413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c711aa1c21d7211f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P07AtanH1 = N3.frac (2453227240148421250624544080993264431995145645399618398421018900751536355387136726265122246447845883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0d0d723ec9b14ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11377382830876310423569 : Int) * (2453227240148421250624544080993264431995145645399618398421018900751536355387136726265122246447845883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-27911305482302723190388286512232331023633992105956575131019385027507292299612520988288016174154255522906665521399362816427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH1) = N3.frac (-27911305482302723190388286512232331023633992105956575131019385027507292299612520988288016174154255522906665521399362816427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-27911305482302723190388286512232331023633992105956575131019385027507292299612520988288016174154255522906665521399362816427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8919584522088835539967371644478203813528796580047302896827215285385836717988742218403433132941523330402497825364170701731413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH1)) = N3.frac (8919584522088835539967371644478203813528796580047302896827215285385836717988742218403433132941523330402497825364170701731413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8919584522088835539967371644478203813528796580047302896827215285385836717988742218403433132941523330402497825364170701731413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8919584522088835539967371644478203813528796580047302896827215285385836717988742218403433132941523330402497825364170701731413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P07AtanDown ^ 2)) * q11EdgeS001G030082P07AtanH1)) = q11EdgeS001G030082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P07AtanDown ^ 2) 0 5 q11EdgeS001G030082P07AtanH1 q11EdgeS001G030082P07AtanH0 q11EdgeS001G030082P07AtanH1_exact hBridge33
theorem q11EdgeS001G030082P07AtanP0_exact : (q11EdgeS001G030082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G030082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3e77650ae388c0b3 : q11EdgeS001G030082P07AtanP1 = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanP1_exact : (q11EdgeS001G030082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G030082P07AtanP1 = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e77650ae388c0b3
  have hBridge2 : q11EdgeS001G030082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge10 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11377382830876310423569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P07AtanP0 * (q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11377382830876310423569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11377382830876310423569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P07AtanP0 * (q11EdgeS001G030082P07AtanDown ^ 2)) = q11EdgeS001G030082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P07AtanDown ^ 2) 0 q11EdgeS001G030082P07AtanP0 q11EdgeS001G030082P07AtanP1 q11EdgeS001G030082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8ababb9d8d060821 : q11EdgeS001G030082P07AtanP2 = N3.frac (129444840080319047234495855798995680190697761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanP2_exact : (q11EdgeS001G030082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G030082P07AtanP2 = N3.frac (129444840080319047234495855798995680190697761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ababb9d8d060821
  have hBridge2 : q11EdgeS001G030082P07AtanP1 = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e77650ae388c0b3
  have hBridge3 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge10 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11377382830876310423569 : Int) * (11377382830876310423569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (129444840080319047234495855798995680190697761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P07AtanP1 * (q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (129444840080319047234495855798995680190697761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129444840080319047234495855798995680190697761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (129444840080319047234495855798995680190697761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P07AtanP1 * (q11EdgeS001G030082P07AtanDown ^ 2)) = q11EdgeS001G030082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P07AtanDown ^ 2) 1 q11EdgeS001G030082P07AtanP1 q11EdgeS001G030082P07AtanP2 q11EdgeS001G030082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9f2e5ead7bb58952 : q11EdgeS001G030082P07AtanP3 = N3.frac (1472743501075351611567317985736368964509208881153555247635569929009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanP3_exact : (q11EdgeS001G030082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G030082P07AtanP3 = N3.frac (1472743501075351611567317985736368964509208881153555247635569929009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f2e5ead7bb58952
  have hBridge2 : q11EdgeS001G030082P07AtanP2 = N3.frac (129444840080319047234495855798995680190697761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ababb9d8d060821
  have hBridge3 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge10 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129444840080319047234495855798995680190697761 : Int) * (11377382830876310423569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1472743501075351611567317985736368964509208881153555247635569929009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P07AtanP2 * (q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (1472743501075351611567317985736368964509208881153555247635569929009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1472743501075351611567317985736368964509208881153555247635569929009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1472743501075351611567317985736368964509208881153555247635569929009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P07AtanP2 * (q11EdgeS001G030082P07AtanDown ^ 2)) = q11EdgeS001G030082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P07AtanDown ^ 2) 2 q11EdgeS001G030082P07AtanP2 q11EdgeS001G030082P07AtanP3 q11EdgeS001G030082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d8a3b6b1327e9321 : q11EdgeS001G030082P07AtanP4 = N3.frac (16755966623419372442894666417785312347389901888977100830750099987957084485710596050413121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanP4_exact : (q11EdgeS001G030082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G030082P07AtanP4 = N3.frac (16755966623419372442894666417785312347389901888977100830750099987957084485710596050413121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8a3b6b1327e9321
  have hBridge2 : q11EdgeS001G030082P07AtanP3 = N3.frac (1472743501075351611567317985736368964509208881153555247635569929009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f2e5ead7bb58952
  have hBridge3 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge10 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1472743501075351611567317985736368964509208881153555247635569929009 : Int) * (11377382830876310423569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16755966623419372442894666417785312347389901888977100830750099987957084485710596050413121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P07AtanP3 * (q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (16755966623419372442894666417785312347389901888977100830750099987957084485710596050413121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16755966623419372442894666417785312347389901888977100830750099987957084485710596050413121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16755966623419372442894666417785312347389901888977100830750099987957084485710596050413121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P07AtanP3 * (q11EdgeS001G030082P07AtanDown ^ 2)) = q11EdgeS001G030082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P07AtanDown ^ 2) 3 q11EdgeS001G030082P07AtanP3 q11EdgeS001G030082P07AtanP4 q11EdgeS001G030082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7140c2a0c3a06a20 : q11EdgeS001G030082P07AtanP5 = N3.frac (190639046976028072130241590180841410720401272045080843850877800064902381705018890357703428225001410540945248849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanP5_exact : (q11EdgeS001G030082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G030082P07AtanP5 = N3.frac (190639046976028072130241590180841410720401272045080843850877800064902381705018890357703428225001410540945248849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7140c2a0c3a06a20
  have hBridge2 : q11EdgeS001G030082P07AtanP4 = N3.frac (16755966623419372442894666417785312347389901888977100830750099987957084485710596050413121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8a3b6b1327e9321
  have hBridge3 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge10 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16755966623419372442894666417785312347389901888977100830750099987957084485710596050413121 : Int) * (11377382830876310423569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (190639046976028072130241590180841410720401272045080843850877800064902381705018890357703428225001410540945248849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P07AtanP4 * (q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (190639046976028072130241590180841410720401272045080843850877800064902381705018890357703428225001410540945248849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (190639046976028072130241590180841410720401272045080843850877800064902381705018890357703428225001410540945248849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (190639046976028072130241590180841410720401272045080843850877800064902381705018890357703428225001410540945248849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P07AtanP4 * (q11EdgeS001G030082P07AtanDown ^ 2)) = q11EdgeS001G030082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P07AtanDown ^ 2) 4 q11EdgeS001G030082P07AtanP4 q11EdgeS001G030082P07AtanP5 q11EdgeS001G030082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_868bcde11982c8ee : q11EdgeS001G030082P07AtanP6 = N3.frac (2168973419959684193456965840353088153308944611213072114926359356024403917284121549783949562741773886124265862131448055106505299722081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanP6_exact : (q11EdgeS001G030082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G030082P07AtanP6 = N3.frac (2168973419959684193456965840353088153308944611213072114926359356024403917284121549783949562741773886124265862131448055106505299722081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_868bcde11982c8ee
  have hBridge2 : q11EdgeS001G030082P07AtanP5 = N3.frac (190639046976028072130241590180841410720401272045080843850877800064902381705018890357703428225001410540945248849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7140c2a0c3a06a20
  have hBridge3 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106664815337 : Int) * (106664815337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11377382830876310423569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P07AtanDown ^ 2) = (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanDown) := pow_two q11EdgeS001G030082P07AtanDown
  have hBridge10 : (q11EdgeS001G030082P07AtanDown ^ 2) = N3.frac (11377382830876310423569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (190639046976028072130241590180841410720401272045080843850877800064902381705018890357703428225001410540945248849 : Int) * (11377382830876310423569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2168973419959684193456965840353088153308944611213072114926359356024403917284121549783949562741773886124265862131448055106505299722081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P07AtanP5 * (q11EdgeS001G030082P07AtanDown ^ 2)) = N3.frac (2168973419959684193456965840353088153308944611213072114926359356024403917284121549783949562741773886124265862131448055106505299722081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2168973419959684193456965840353088153308944611213072114926359356024403917284121549783949562741773886124265862131448055106505299722081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2168973419959684193456965840353088153308944611213072114926359356024403917284121549783949562741773886124265862131448055106505299722081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P07AtanP5 * (q11EdgeS001G030082P07AtanDown ^ 2)) = q11EdgeS001G030082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P07AtanDown ^ 2) 5 q11EdgeS001G030082P07AtanP5 q11EdgeS001G030082P07AtanP6 q11EdgeS001G030082P07AtanP5_exact hBridge19
def q11EdgeS001G030082P07AtanSeries : QI := ⟨((14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023 : Rat) / (45045 * 2 ^ 520)), ((14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G030082P07AtanShifted : QI := ⟨((14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023 : Rat) / (45045 * 2 ^ 520)), ((14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G030082P07AtanPositive : QI := ⟨((4347081571247432461041626836287511023802022681049378759236380904039646220706497718557481494389249779741893295100749298428620514685184800382986177929200732959648808134661624307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4347081571250145138836021713983374522762639828564338078099463468491874067975648695121488784525873936760600120542095441831111890115682269531253512966503405930753878110723124749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G030082P07AtanValue : QI := ⟨((1620776746871 : Rat) / 1099511627776), ((1620776746873 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4886c6123abce794 : q11EdgeS001G030082P07AtanSeries.lo = N3.frac (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43911fff5d71b70d : q11EdgeS001G030082P07AtanSeries.hi = N3.frac (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanSeries_exact : atser q11EdgeS001G030082P07AtanRatio = q11EdgeS001G030082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082P07AtanRatio q11EdgeS001G030082P07AtanDown q11EdgeS001G030082P07AtanUp q11EdgeS001G030082P07AtanH0 q11EdgeS001G030082P07AtanP6 q11EdgeS001G030082P07AtanSeries
    q11EdgeS001G030082P07AtanDown_exact q11EdgeS001G030082P07AtanUp_exact q11EdgeS001G030082P07AtanH0_exact q11EdgeS001G030082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P07AtanDown = N3.frac (106664815337) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082P07AtanUp = N3.frac (53332407669) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G030082P07AtanH0 = N3.frac (8919584522088835539967371644478203813528796580047302896827215285385836717988742218403433132941523330402497825364170701731413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c711aa1c21d7211f
  have hBridge7 : q11EdgeS001G030082P07AtanP6 = N3.frac (2168973419959684193456965840353088153308944611213072114926359356024403917284121549783949562741773886124265862131448055106505299722081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_868bcde11982c8ee
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (106664815337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106664815337 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (106664815337 : Int) * (8919584522088835539967371644478203813528796580047302896827215285385836717988742218403433132941523330402497825364170701731413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (951405835931369040379982379463517625491498269542582702214980081611624028319503334770897918092034957656859668426013342676326873817081181 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanH0) = N3.frac (951405835931369040379982379463517625491498269542582702214980081611624028319503334770897918092034957656859668426013342676326873817081181) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (106664815337 : Int) * (2168973419959684193456965840353088153308944611213072114926359356024403917284121549783949562741773886124265862131448055106505299722081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (231353149310861064479925045017579170750380922465403596699084162064045282302610247669967232356373206979253684818944008018343187662267607286356297 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanP6) = N3.frac (231353149310861064479925045017579170750380922465403596699084162064045282302610247669967232356373206979253684818944008018343187662267607286356297) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (231353149310861064479925045017579170750380922465403596699084162064045282302610247669967232356373206979253684818944008018343187662267607286356297 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (231353149310861064479925045017579170750380922465403596699084162064045282302610247669967232356373206979253684818944008018343187662267607286356297 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanP6) / (13 : Rat)) = N3.frac (231353149310861064479925045017579170750380922465403596699084162064045282302610247669967232356373206979253684818944008018343187662267607286356297) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((951405835931369040379982379463517625491498269542582702214980081611624028319503334770897918092034957656859668426013342676326873817081181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (231353149310861064479925045017579170750380922465403596699084162064045282302610247669967232356373206979253684818944008018343187662267607286356297 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanH0) - ((q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanP6) / (13 : Rat))) = N3.frac (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((951405835931369040379982379463517625491498269542582702214980081611624028319503334770897918092034957656859668426013342676326873817081181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (231353149310861064479925045017579170750380922465403596699084162064045282302610247669967232356373206979253684818944008018343187662267607286356297 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14952328039863934111525126574912638511804849506570723528048681642526407549240624744175593786760152754180666208956188841676182096644098100352013181836380207529233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanH0) + ((q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanP6) / (13 : Rat))) = N3.frac (14952328039863934111525126574912638511804849506570723528048681642526407549240624744175593786760152754180666208956188841676182096644098100352013181836380207529233) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((53332407669 : Int) * 1099511627776 - (106664815337 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G030082P07AtanUp - q11EdgeS001G030082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14952328039863934111525126574912638511804849506570723528048681642526407549240624744175593786760152754180666208956188841676182096644098100352013181836380207529233 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanH0) + ((q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P07AtanUp - q11EdgeS001G030082P07AtanDown)) = N3.frac (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082P07AtanSeries.lo = N3.frac (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4886c6123abce794
  have hBridge52 : q11EdgeS001G030082P07AtanSeries.hi = N3.frac (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43911fff5d71b70d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanH0) - ((q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanP6) / (13 : Rat))) = q11EdgeS001G030082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanH0) + ((q11EdgeS001G030082P07AtanDown * q11EdgeS001G030082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P07AtanUp - q11EdgeS001G030082P07AtanDown)) = q11EdgeS001G030082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f12fdc1ba2509a00 : q11EdgeS001G030082P07AtanShifted.lo = N3.frac (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39fca387857baa7c : q11EdgeS001G030082P07AtanShifted.hi = N3.frac (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanShifted_exact : atanS q11EdgeS001G030082P07AtanReduced = q11EdgeS001G030082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082P07AtanReduced q11EdgeS001G030082P07AtanRatio q11EdgeS001G030082P07AtanIndex q11EdgeS001G030082P07AtanSeries q11EdgeS001G030082P07AtanShifted
    q11EdgeS001G030082P07AtanIndex_exact q11EdgeS001G030082P07AtanRatio_exact q11EdgeS001G030082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P07AtanSeries.lo = N3.frac (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4886c6123abce794
  have hBridge5 : q11EdgeS001G030082P07AtanSeries.hi = N3.frac (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43911fff5d71b70d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082P07AtanSeries.lo) = N3.frac (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082P07AtanSeries.hi) = N3.frac (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082P07AtanShifted.lo = N3.frac (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f12fdc1ba2509a00
  have hBridge17 : q11EdgeS001G030082P07AtanShifted.hi = N3.frac (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39fca387857baa7c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082P07AtanSeries.lo) = q11EdgeS001G030082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082P07AtanSeries.hi) = q11EdgeS001G030082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_39776e0439033599 : q11EdgeS001G030082P07AtanPositive.lo = N3.frac (4347081571247432461041626836287511023802022681049378759236380904039646220706497718557481494389249779741893295100749298428620514685184800382986177929200732959648808134661624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23fb779e03656f1f : q11EdgeS001G030082P07AtanPositive.hi = N3.frac (4347081571250145138836021713983374522762639828564338078099463468491874067975648695121488784525873936760600120542095441831111890115682269531253512966503405930753878110723124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P07AtanPositive_exact : atanP q11EdgeS001G030082P07AtanMagnitude = q11EdgeS001G030082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082P07AtanMagnitude q11EdgeS001G030082P07AtanReduced q11EdgeS001G030082P07AtanShifted q11EdgeS001G030082P07AtanPositive
    q11EdgeS001G030082P07AtanReduced_exact q11EdgeS001G030082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P07AtanMagnitude = N3.frac (31941605023023239867) (3098689741250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3098689741250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3098689741249999999 rfl
  have hInt7 : (1 : Int) * 3098689741250000000 < (31941605023023239867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28842915281773239866 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082P07AtanShifted.lo = N3.frac (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f12fdc1ba2509a00
  have hBridge24 : q11EdgeS001G030082P07AtanShifted.hi = N3.frac (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39fca387857baa7c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14952328040004553274974110444975222559020882682813169131385025268016858274486949614150730129118471942593161204797083245788545857972423554416486722648002048507153 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4347081571247432461041626836287511023802022681049378759236380904039646220706497718557481494389249779741893295100749298428620514685184800382986177929200732959648808134661624307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P07AtanShifted.hi) = N3.frac (4347081571247432461041626836287511023802022681049378759236380904039646220706497718557481494389249779741893295100749298428620514685184800382986177929200732959648808134661624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14952328039862330834200402307735792631242877682917423388255996395601282895997520910369236697743799881260436542631822613640386814668530982061513667317885758391023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4347081571250145138836021713983374522762639828564338078099463468491874067975648695121488784525873936760600120542095441831111890115682269531253512966503405930753878110723124749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P07AtanShifted.lo) = N3.frac (4347081571250145138836021713983374522762639828564338078099463468491874067975648695121488784525873936760600120542095441831111890115682269531253512966503405930753878110723124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082P07AtanPositive.lo = N3.frac (4347081571247432461041626836287511023802022681049378759236380904039646220706497718557481494389249779741893295100749298428620514685184800382986177929200732959648808134661624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39776e0439033599
  have hBridge46 : q11EdgeS001G030082P07AtanPositive.hi = N3.frac (4347081571250145138836021713983374522762639828564338078099463468491874067975648695121488784525873936760600120542095441831111890115682269531253512966503405930753878110723124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23fb779e03656f1f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4347081571247432461041626836287511023802022681049378759236380904039646220706497718557481494389249779741893295100749298428620514685184800382986177929200732959648808134661624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4347081571247432461041626836287511023802022681049378759236380904039646220706497718557481494389249779741893295100749298428620514685184800382986177929200732959648808134661624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P07AtanShifted.hi) = q11EdgeS001G030082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4347081571250145138836021713983374522762639828564338078099463468491874067975648695121488784525873936760600120542095441831111890115682269531253512966503405930753878110723124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4347081571250145138836021713983374522762639828564338078099463468491874067975648695121488784525873936760600120542095441831111890115682269531253512966503405930753878110723124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P07AtanShifted.lo) = q11EdgeS001G030082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082P07AtanValue_exact : atanI q11EdgeS001G030082P07AtanArgument = q11EdgeS001G030082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082P07AtanArgument q11EdgeS001G030082P07AtanMagnitude q11EdgeS001G030082P07AtanPositive q11EdgeS001G030082P07AtanValue
    q11EdgeS001G030082P07AtanMagnitude_exact q11EdgeS001G030082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P07AtanArgument = N3.frac (31941605023023239867) (3098689741250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3098689741250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3098689741249999999 rfl
  have hInt7 : (0 : Int) * 3098689741250000000 ≤ (31941605023023239867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31941605023023239867 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P07AtanPositive.lo = N3.frac (4347081571247432461041626836287511023802022681049378759236380904039646220706497718557481494389249779741893295100749298428620514685184800382986177929200732959648808134661624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39776e0439033599
  have hBridge10 : q11EdgeS001G030082P07AtanPositive.hi = N3.frac (4347081571250145138836021713983374522762639828564338078099463468491874067975648695121488784525873936760600120542095441831111890115682269531253512966503405930753878110723124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23fb779e03656f1f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1620776746871 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4347081571247432461041626836287511023802022681049378759236380904039646220706497718557481494389249779741893295100749298428620514685184800382986177929200732959648808134661624307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1088038588855213915422692134535260810421914326357797533442393913756933727278939072092766618208547077634043549668470806601986314692833328899722011874750511040112748749737951232 rfl
  have hInt13 : (4347081571247432461041626836287511023802022681049378759236380904039646220706497718557481494389249779741893295100749298428620514685184800382986177929200732959648808134661624307 : Int) * 1099511627776 < ((1620776746871 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1860959009798420295272190463336723265810058492922399535403103279760873209902032234401571407967859977543190264062048061370217511729354821702021658630518327359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G030082P07AtanPositive.lo) = N3.frac (1620776746871) 1099511627776 := root129_rdn_cert (1620776746871 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1620776746873 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4347081571250145138836021713983374522762639828564338078099463468491874067975648695121488784525873936760600120542095441831111890115682269531253512966503405930753878110723124749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1121661767548501129023121540754320715900775500645732578550370860779633421489650797248764909194296945992797481071167272017187544930403015172197980225015375545878453218101428223 rfl
  have hInt17 : (4347081571250145138836021713983374522762639828564338078099463468491874067975648695121488784525873936760600120542095441831111890115682269531253512966503405930753878110723124749 : Int) * 1099511627776 ≤ (1620776746873 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1827335831105133081671761057117663360331197318634464490295126332738173515691320509245573116982110109184436332659351595955016281491785135429545690280253462854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G030082P07AtanPositive.hi) = N3.frac (1620776746873) 1099511627776 := root129_rup_cert (1620776746873 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082P07AtanValue.lo = N3.frac (1620776746871) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G030082P07AtanValue.hi = N3.frac (1620776746873) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1620776746871 : Int) * 1099511627776 = (1620776746871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082P07AtanPositive.lo) = q11EdgeS001G030082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1620776746873 : Int) * 1099511627776 = (1620776746873 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082P07AtanPositive.hi) = q11EdgeS001G030082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082P07 : EV := ⟨⟨((-854716494353 : Rat) / 1099511627776), ((-854716494351 : Rat) / 1099511627776)⟩, ⟨((542701000961 : Rat) / 2199023255552), ((542701000963 : Rat) / 2199023255552)⟩, ⟨((1620776746871 : Rat) / 1099511627776), ((1620776746873 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G030082P07AtU_exact : edge q11EdgeS001G030082P07U q11EdgeS001G030082Y = q11EdgeS001G030082P07 := by
  refine q11Edge082_exact q11EdgeS001G030082P07U q11EdgeS001G030082Y q11EdgeS001G030082P07LogArgument q11EdgeS001G030082P07AtanArgument q11EdgeS001G030082P07LogValue q11EdgeS001G030082P07AtanValue q11EdgeS001G030082P07
    q11EdgeS001G030082P07LogArgument_exact q11EdgeS001G030082P07AtanArgument_exact q11EdgeS001G030082P07LogValue_exact q11EdgeS001G030082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P07U = N3.frac (31941605023023239867) (25073239473789805625) := rfl
  have hBridge5 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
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
  have hInt17 : 0 < (25073239473789805625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25073239473789805624 rfl
  have hInt18 : (0 : Int) * 25073239473789805625 ≤ (31941605023023239867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31941605023023239867 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082P07LogValue.lo = N3.frac (542701000961) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G030082P07LogValue.hi = N3.frac (542701000963) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (542701000961 : Int) * (2199023255552 : Int) = (542701000961 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.lo) = N3.frac (542701000961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (542701000963 : Int) * (2199023255552 : Int) = (542701000963 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.hi) = N3.frac (542701000963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082P07AtanValue.lo = N3.frac (1620776746871) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G030082P07AtanValue.hi = N3.frac (1620776746873) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((542701000961 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1656322254591 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1656322254591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25073239473789805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55136636694888173740836782080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31941605023023239867 : Int) * (-1656322254591 : Int) * (55136636694888173740836782080000 : Int) = (-52905591246989063119498834979397 : Int) * 25073239473789805625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.lo) - (1 : Rat))) = N3.frac (-52905591246989063119498834979397) (55136636694888173740836782080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (1620776746871 : Int) * (344603979343051085880229888 : Int) = (62778553479821446714109375 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082P07AtanValue.lo) = N3.frac (62778553479821446714109375) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55136636694888173740836782080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55136636694888173740836782080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-52905591246989063119498834979397 : Int) * 344603979343051085880229888 + (62778553479821446714109375 : Int) * 55136636694888173740836782080000) * (55136636694888173740836782080000 : Int) = (-42861022690217631645241334979397 : Int) * 55136636694888173740836782080000 * 344603979343051085880229888 := rfl
  have hBridge57 : ((q11EdgeS001G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P07AtanValue.lo)) = N3.frac (-42861022690217631645241334979397) (55136636694888173740836782080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((542701000963 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1656322254589 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1656322254589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25073239473789805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55136636694888173740836782080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31941605023023239867 : Int) * (-1656322254589 : Int) * (55136636694888173740836782080000 : Int) = (-52905591246925179909452788499663 : Int) * 25073239473789805625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.hi) - (1 : Rat))) = N3.frac (-52905591246925179909452788499663) (55136636694888173740836782080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (1620776746873 : Int) * (344603979343051085880229888 : Int) = (62778553479898913957640625 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082P07AtanValue.hi) = N3.frac (62778553479898913957640625) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55136636694888173740836782080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55136636694888173740836782080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52905591246925179909452788499663 : Int) * 344603979343051085880229888 + (62778553479898913957640625 : Int) * 55136636694888173740836782080000) * (55136636694888173740836782080000 : Int) = (-42861022690141353676230288499663 : Int) * 55136636694888173740836782080000 * 344603979343051085880229888 := rfl
  have hBridge77 : ((q11EdgeS001G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P07AtanValue.hi)) = N3.frac (-42861022690141353676230288499663) (55136636694888173740836782080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55136636694888173740836782080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-854716494353 : Int) * 55136636694888173740836782080000 ≤ (-42861022690217631645241334979397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4541573171535148618928701308928 rfl
  have hInt80 : (-42861022690217631645241334979397 : Int) * 1099511627776 < ((-854716494353 : Int)+1) * 55136636694888173740836782080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50595063523353025121908080771071 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P07AtanValue.lo))) = N3.frac (-854716494353) 1099511627776 := root129_rdn_cert (-854716494353 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55136636694888173740836782080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-854716494351 : Int)-1) * 55136636694888173740836782080000 < (-42861022690141353676230288499663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33273450347429974735616854720511 rfl
  have hInt84 : (-42861022690141353676230288499663 : Int) * 1099511627776 ≤ (-854716494351 : Int) * 55136636694888173740836782080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21863186347458199005219927359488 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P07AtanValue.hi))) = N3.frac (-854716494351) 1099511627776 := root129_rup_cert (-854716494351 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082P07.g.lo = N3.frac (-854716494353) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-854716494353 : Int) * 1099511627776 = (-854716494353 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P07AtanValue.lo))) = q11EdgeS001G030082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082P07.g.hi = N3.frac (-854716494351) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-854716494351 : Int) * 1099511627776 = (-854716494351 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P07AtanValue.hi))) = q11EdgeS001G030082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082P07.l.lo = N3.frac (542701000961) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (542701000961 : Int) * 2199023255552 = (542701000961 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.lo) = q11EdgeS001G030082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082P07.l.hi = N3.frac (542701000963) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (542701000963 : Int) * 2199023255552 = (542701000963 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P07LogValue.hi) = q11EdgeS001G030082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082P07.a.lo = N3.frac (1620776746871) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1620776746871 : Int) * 1099511627776 = (1620776746871 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G030082P07AtanValue.lo = q11EdgeS001G030082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082P07.a.hi = N3.frac (1620776746873) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1620776746873 : Int) * 1099511627776 = (1620776746873 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G030082P07AtanValue.hi = q11EdgeS001G030082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082P07_exact : edge (q11EdgeS001G030082X - pinnedEdge 7) q11EdgeS001G030082Y = q11EdgeS001G030082P07 := by
  rw [q11EdgeS001G030082P07U_exact]
  exact q11EdgeS001G030082P07AtU_exact

end Li2Lean.P0.Q11Data
end
