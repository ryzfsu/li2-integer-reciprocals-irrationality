/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G013.Coordinates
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
def q11EdgeS004G013082P03U : Rat := ((2114341101198860097231 : Rat) / 1395006319402915251250)
def q11EdgeS004G013082P03LogArgument : Rat := ((5420972841694843191238420770932722773867361 : Rat) / 1946042631174068404192785997189850626562500)
def q11EdgeS004G013082P03AtanArgument : Rat := ((2114341101198860097231 : Rat) / 974953614012500000000)
theorem q11EdgeS004G013082P03U_exact : q11EdgeS004G013082X - pinnedEdge 3 = q11EdgeS004G013082P03U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1395006319402915251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 32 - (20 : Int) * 5580025277611661005000) * (1395006319402915251250 : Int) = (2114341101198860097231 : Int) * 5580025277611661005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G013082X - pinnedEdge 3) = N3.frac (2114341101198860097231) (1395006319402915251250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082P03U = N3.frac (2114341101198860097231) (1395006319402915251250) := rfl
  have hInt9 : (1395006319402915251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1395006319402915251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2114341101198860097231 : Int) * 1395006319402915251250 = (2114341101198860097231 : Int) * 1395006319402915251250 := rfl
  have hBridge12 : (q11EdgeS004G013082X - pinnedEdge 3) = q11EdgeS004G013082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082P03LogArgument_exact : q11EdgeS004G013082P03U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082P03LogArgument := by
  have hBridge1 : q11EdgeS004G013082P03U = N3.frac (2114341101198860097231) (1395006319402915251250) := rfl
  have hInt2 : (1395006319402915251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1395006319402915251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1946042631174068404192785997189850626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2114341101198860097231 : Int) * (2114341101198860097231 : Int) * (1946042631174068404192785997189850626562500 : Int) = (4470438292218808354888264520932722773867361 : Int) * 1395006319402915251250 * 1395006319402915251250 := rfl
  have hBridge6 : (q11EdgeS004G013082P03U * q11EdgeS004G013082P03U) = N3.frac (4470438292218808354888264520932722773867361) (1946042631174068404192785997189850626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03U ^ 2) = (q11EdgeS004G013082P03U * q11EdgeS004G013082P03U) := pow_two q11EdgeS004G013082P03U
  have hBridge8 : (q11EdgeS004G013082P03U ^ 2) = N3.frac (4470438292218808354888264520932722773867361) (1946042631174068404192785997189850626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt10 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779962891210000000 : Int) * (779962891210000000 : Int) * (1245467283951403778683383038201504401 : Int) = (608342111664662295264100000000000000 : Int) * 1116005055522332201 * 1116005055522332201 := rfl
  have hBridge14 : (q11EdgeS004G013082Y * q11EdgeS004G013082Y) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G013082Y ^ 2) = (q11EdgeS004G013082Y * q11EdgeS004G013082Y) := pow_two q11EdgeS004G013082Y
  have hBridge16 : (q11EdgeS004G013082Y ^ 2) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := hBridge15.trans hBridge14
  have hInt17 : (1946042631174068404192785997189850626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1946042631174068404192785997189850626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4470438292218808354888264520932722773867361 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 1946042631174068404192785997189850626562500) * (1946042631174068404192785997189850626562500 : Int) = (5420972841694843191238420770932722773867361 : Int) * 1946042631174068404192785997189850626562500 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082P03U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (5420972841694843191238420770932722773867361) (1946042631174068404192785997189850626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082P03LogArgument = N3.frac (5420972841694843191238420770932722773867361) (1946042631174068404192785997189850626562500) := rfl
  have hInt23 : (1946042631174068404192785997189850626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1946042631174068404192785997189850626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5420972841694843191238420770932722773867361 : Int) * 1946042631174068404192785997189850626562500 = (5420972841694843191238420770932722773867361 : Int) * 1946042631174068404192785997189850626562500 := rfl
  have hBridge26 : ((q11EdgeS004G013082P03U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082P03AtanArgument_exact : q11EdgeS004G013082P03U / q11EdgeS004G013082Y = q11EdgeS004G013082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G013082P03U = N3.frac (2114341101198860097231) (1395006319402915251250) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (1395006319402915251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (974953614012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2114341101198860097231 : Int) * 1116005055522332201 * (974953614012500000000 : Int) = (2114341101198860097231 : Int) * 1395006319402915251250 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082P03U / q11EdgeS004G013082Y) = N3.frac (2114341101198860097231) (974953614012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082P03AtanArgument = N3.frac (2114341101198860097231) (974953614012500000000) := rfl
  have hInt10 : (974953614012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (974953614012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2114341101198860097231 : Int) * 974953614012500000000 = (2114341101198860097231 : Int) * 974953614012500000000 := rfl
  have hBridge13 : (q11EdgeS004G013082P03U / q11EdgeS004G013082Y) = q11EdgeS004G013082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082P03LogK : Int := 2
def q11EdgeS004G013082P03LogDown : Rat := ((382855350765 : Rat) / 549755813888)
def q11EdgeS004G013082P03LogUp : Rat := ((765710701531 : Rat) / 1099511627776)
def q11EdgeS004G013082P03LogY : Rat := ((-166900463123 : Rat) / 932611164653)
theorem q11EdgeS004G013082P03LogK_exact : logRed q11EdgeS004G013082P03LogArgument = q11EdgeS004G013082P03LogK := by
  have hBridge1 : q11EdgeS004G013082P03LogArgument = N3.frac (5420972841694843191238420770932722773867361) (1946042631174068404192785997189850626562500) := rfl
  have hInt2 : (1946042631174068404192785997189850626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-244255182000469747265434314329813319193759 : Int) * 5420972841694843191238420770932722773867361 + (680406835316312383128058444676145490401872 : Int) * 1946042631174068404192785997189850626562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082P03LogArgument.num = (5420972841694843191238420770932722773867361 : Int) ∧ q11EdgeS004G013082P03LogArgument.den = (1946042631174068404192785997189850626562500 : Nat) := N3.canonical hInt2 (-244255182000469747265434314329813319193759) (680406835316312383128058444676145490401872) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5420972841694843191238420770932722773867361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5420972841694843191238420770932722773867361 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5420972841694843191238420770932722773867361 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1946042631174068404192785997189850626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1946042631174068404192785997189850626562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1946042631174068404192785997189850626562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1946042631174068404192785997189850626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3892085262348136808385571994379701253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5420972841694843191238420770932722773867361 : Int) * 1 * (3892085262348136808385571994379701253125000 : Int) = (5420972841694843191238420770932722773867361 : Int) * 1946042631174068404192785997189850626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082P03LogArgument / pow2z (1 : Int)) = N3.frac (5420972841694843191238420770932722773867361) (3892085262348136808385571994379701253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3892085262348136808385571994379701253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3892085262348136808385571994379701253124999 rfl
  have hInt41 : (4 : Int) * 3892085262348136808385571994379701253125000 < (5420972841694843191238420770932722773867361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 694577475691982340172974335279363309102082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G013082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G013082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5420972841694843191238420770932722773867361 : Int) - (Nat.log2 1946042631174068404192785997189850626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G013082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G013082P03LogDown_exact : rdn (q11EdgeS004G013082P03LogArgument / pow2z q11EdgeS004G013082P03LogK) = q11EdgeS004G013082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G013082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P03LogArgument = N3.frac (5420972841694843191238420770932722773867361) (1946042631174068404192785997189850626562500) := rfl
  have hInt10 : (1946042631174068404192785997189850626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5420972841694843191238420770932722773867361 : Int) * 1 * (7784170524696273616771143988759402506250000 : Int) = (5420972841694843191238420770932722773867361 : Int) * 1946042631174068404192785997189850626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P03LogArgument / pow2z q11EdgeS004G013082P03LogK) = N3.frac (5420972841694843191238420770932722773867361) (7784170524696273616771143988759402506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7784170524696273616771143988759402506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (765710701530 : Int) * 7784170524696273616771143988759402506250000 ≤ (5420972841694843191238420770932722773867361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7053538588963446066242315434320338264919136 rfl
  have hInt18 : (5420972841694843191238420770932722773867361 : Int) * 1099511627776 < ((765710701530 : Int)+1) * 7784170524696273616771143988759402506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730631935732827550528828554439064241330863 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082P03LogArgument / pow2z q11EdgeS004G013082P03LogK)) = N3.frac (765710701530) 1099511627776 := root129_rdn_cert (765710701530 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P03LogDown = N3.frac (382855350765) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (765710701530 : Int) * 549755813888 = (382855350765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082P03LogArgument / pow2z q11EdgeS004G013082P03LogK)) = q11EdgeS004G013082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P03LogUp_exact : rup (q11EdgeS004G013082P03LogArgument / pow2z q11EdgeS004G013082P03LogK) = q11EdgeS004G013082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G013082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P03LogArgument = N3.frac (5420972841694843191238420770932722773867361) (1946042631174068404192785997189850626562500) := rfl
  have hInt10 : (1946042631174068404192785997189850626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5420972841694843191238420770932722773867361 : Int) * 1 * (7784170524696273616771143988759402506250000 : Int) = (5420972841694843191238420770932722773867361 : Int) * 1946042631174068404192785997189850626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P03LogArgument / pow2z q11EdgeS004G013082P03LogK) = N3.frac (5420972841694843191238420770932722773867361) (7784170524696273616771143988759402506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7784170524696273616771143988759402506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((765710701531 : Int)-1) * 7784170524696273616771143988759402506250000 < (5420972841694843191238420770932722773867361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7053538588963446066242315434320338264919135 rfl
  have hInt18 : (5420972841694843191238420770932722773867361 : Int) * 1099511627776 ≤ (765710701531 : Int) * 7784170524696273616771143988759402506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730631935732827550528828554439064241330864 rfl
  have hBridge19 : (rup (q11EdgeS004G013082P03LogArgument / pow2z q11EdgeS004G013082P03LogK)) = N3.frac (765710701531) 1099511627776 := root129_rup_cert (765710701531 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P03LogUp = N3.frac (765710701531) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (765710701531 : Int) * 1099511627776 = (765710701531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082P03LogArgument / pow2z q11EdgeS004G013082P03LogK)) = q11EdgeS004G013082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P03LogY_exact : logCoordinate q11EdgeS004G013082P03LogDown = q11EdgeS004G013082P03LogY := by
  have hBridge1 : q11EdgeS004G013082P03LogDown = N3.frac (382855350765) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((382855350765 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-166900463123 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082P03LogDown - (1 : Rat)) = N3.frac (-166900463123) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((382855350765 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (932611164653 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082P03LogDown + (1 : Rat)) = N3.frac (932611164653) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-166900463123 : Int) * 549755813888 * (932611164653 : Int) = (-166900463123 : Int) * 549755813888 * (932611164653 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082P03LogDown - (1 : Rat)) / (q11EdgeS004G013082P03LogDown + (1 : Rat))) = N3.frac (-166900463123) (932611164653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082P03LogDown = ((q11EdgeS004G013082P03LogDown - (1 : Rat)) / (q11EdgeS004G013082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082P03LogDown = N3.frac (-166900463123) (932611164653) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt23 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-166900463123 : Int) * 932611164653 = (-166900463123 : Int) * 932611164653 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082P03LogDown = q11EdgeS004G013082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082P03LogH0 : Rat := ((249065340569684971700265651181152788340409984370495217635863772206325082243282834496259056296656444738578203615343888680916 : Rat) / 246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255)
def q11EdgeS004G013082P03LogH1 : Rat := ((96282455644005320219146385690449619193348050068838020983940695646927313785395367191004589977601509 : Rat) / 283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695)
def q11EdgeS004G013082P03LogH2 : Rat := ((66666888655045580749896702442105955861492526795428098712470105334059800736 : Rat) / 325693326936413180015719297172603019880434309098137830916973445340520724855)
def q11EdgeS004G013082P03LogH3 : Rat := ((10972402231419661052473707010022106188525974833257 : Rat) / 74892380588185921851606397638856362133671947580819)
def q11EdgeS004G013082P03LogH4 : Rat := ((9818101310105722788932660 : Rat) / 86106594859107082584430491)
def q11EdgeS004G013082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P03LogP1 : Rat := ((27855764590671882913129 : Rat) / 869763584435425076610409)
def q11EdgeS004G013082P03LogP2 : Rat := ((775943620930929492620781115253174711360570641 : Rat) / 756488692809958806581882804432892546804767147281)
def q11EdgeS004G013082P03LogP3 : Rat := ((21614502840285511856787558294809845334401026905195936123382870845689 : Rat) / 657966317043258949526705650853743474505927897167955213973683727960647929)
def q11EdgeS004G013082P03LogP4 : Rat := ((602088502863402001804494091825556164968184580809781535593022597584997686790530689151150881 : Rat) / 572275142349320220986052295605009208377156063989614594461804066505016027142908296194798745692961)
def q11EdgeS004G013082P03LogP5 : Rat := ((16771635598513000066066083420870349482316778424514535178564999252830313102363310444152473950545855000129294816649 : Rat) / 497744079093037883068186331774335079956778878189221610160635509857253963491148216312900955056540587752257123649730631049)
def q11EdgeS004G013082P03LogP6 : Rat := ((467186733032710459278858221100032197678282447767267291127237474123744694891294287550932695028257993945221092112464657931972610049884721 : Rat) / 432919674363470352396622157184805066220904179821043439395639157012754198608703142036406972122977293952177988749339985161752795609947209491989041)
theorem q11EdgeS004G013082P03LogH6_exact : hsum (q11EdgeS004G013082P03LogY ^ 2) 6 0 = q11EdgeS004G013082P03LogH6 := by
  have hBridge1 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt2 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge6 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge8 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082P03LogH5_exact : hsum (q11EdgeS004G013082P03LogY ^ 2) 5 1 = q11EdgeS004G013082P03LogH5 := by
  have hBridge1 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt2 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge6 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge8 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27855764590671882913129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 869763584435425076610409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH6)) = q11EdgeS004G013082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P03LogY ^ 2) 5 0 q11EdgeS004G013082P03LogH6 q11EdgeS004G013082P03LogH5 q11EdgeS004G013082P03LogH6_exact hBridge32
theorem q11EdgeS004G013082P03LogH4_exact : hsum (q11EdgeS004G013082P03LogY ^ 2) 4 2 = q11EdgeS004G013082P03LogH4 := by
  have hBridge1 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt2 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge6 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge8 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P03LogH4 = N3.frac (9818101310105722788932660) (86106594859107082584430491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9567399428789675842714499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27855764590671882913129 : Int) * (1 : Int) * (9567399428789675842714499 : Int) = (27855764590671882913129 : Int) * 869763584435425076610409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH5) = N3.frac (27855764590671882913129) (9567399428789675842714499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9567399428789675842714499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86106594859107082584430491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9567399428789675842714499 + (27855764590671882913129 : Int) * 9) * (86106594859107082584430491 : Int) = (9818101310105722788932660 : Int) * 9 * 9567399428789675842714499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH5)) = N3.frac (9818101310105722788932660) (86106594859107082584430491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86106594859107082584430491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86106594859107082584430491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9818101310105722788932660 : Int) * 86106594859107082584430491 = (9818101310105722788932660 : Int) * 86106594859107082584430491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH5)) = q11EdgeS004G013082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P03LogY ^ 2) 4 1 q11EdgeS004G013082P03LogH5 q11EdgeS004G013082P03LogH4 q11EdgeS004G013082P03LogH5_exact hBridge32
theorem q11EdgeS004G013082P03LogH3_exact : hsum (q11EdgeS004G013082P03LogY ^ 2) 3 3 = q11EdgeS004G013082P03LogH3 := by
  have hBridge1 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt2 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge6 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge8 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P03LogH3 = N3.frac (10972402231419661052473707010022106188525974833257) (74892380588185921851606397638856362133671947580819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P03LogH4 = N3.frac (9818101310105722788932660) (86106594859107082584430491) := rfl
  have hInt19 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86106594859107082584430491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74892380588185921851606397638856362133671947580819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27855764590671882913129 : Int) * (9818101310105722788932660 : Int) * (74892380588185921851606397638856362133671947580819 : Int) = (273490718821672216529935918756911598001410893140 : Int) * 869763584435425076610409 * 86106594859107082584430491 := rfl
  have hBridge23 : ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH4) = N3.frac (273490718821672216529935918756911598001410893140) (74892380588185921851606397638856362133671947580819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74892380588185921851606397638856362133671947580819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (74892380588185921851606397638856362133671947580819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74892380588185921851606397638856362133671947580819 + (273490718821672216529935918756911598001410893140 : Int) * 7) * (74892380588185921851606397638856362133671947580819 : Int) = (10972402231419661052473707010022106188525974833257 : Int) * 7 * 74892380588185921851606397638856362133671947580819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH4)) = N3.frac (10972402231419661052473707010022106188525974833257) (74892380588185921851606397638856362133671947580819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74892380588185921851606397638856362133671947580819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74892380588185921851606397638856362133671947580819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10972402231419661052473707010022106188525974833257 : Int) * 74892380588185921851606397638856362133671947580819 = (10972402231419661052473707010022106188525974833257 : Int) * 74892380588185921851606397638856362133671947580819 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH4)) = q11EdgeS004G013082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P03LogY ^ 2) 3 2 q11EdgeS004G013082P03LogH4 q11EdgeS004G013082P03LogH3 q11EdgeS004G013082P03LogH4_exact hBridge32
theorem q11EdgeS004G013082P03LogH2_exact : hsum (q11EdgeS004G013082P03LogY ^ 2) 2 4 = q11EdgeS004G013082P03LogH2 := by
  have hBridge1 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt2 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge6 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge8 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P03LogH2 = N3.frac (66666888655045580749896702442105955861492526795428098712470105334059800736) (325693326936413180015719297172603019880434309098137830916973445340520724855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P03LogH3 = N3.frac (10972402231419661052473707010022106188525974833257) (74892380588185921851606397638856362133671947580819) := rfl
  have hInt19 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74892380588185921851606397638856362133671947580819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65138665387282636003143859434520603976086861819627566183394689068104144971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27855764590671882913129 : Int) * (10972402231419661052473707010022106188525974833257 : Int) * (65138665387282636003143859434520603976086861819627566183394689068104144971 : Int) = (305644653552588949350568601517070377081132995160106505815083253191131153 : Int) * 869763584435425076610409 * 74892380588185921851606397638856362133671947580819 := rfl
  have hBridge23 : ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH3) = N3.frac (305644653552588949350568601517070377081132995160106505815083253191131153) (65138665387282636003143859434520603976086861819627566183394689068104144971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65138665387282636003143859434520603976086861819627566183394689068104144971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (325693326936413180015719297172603019880434309098137830916973445340520724855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65138665387282636003143859434520603976086861819627566183394689068104144971 + (305644653552588949350568601517070377081132995160106505815083253191131153 : Int) * 5) * (325693326936413180015719297172603019880434309098137830916973445340520724855 : Int) = (66666888655045580749896702442105955861492526795428098712470105334059800736 : Int) * 5 * 65138665387282636003143859434520603976086861819627566183394689068104144971 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH3)) = N3.frac (66666888655045580749896702442105955861492526795428098712470105334059800736) (325693326936413180015719297172603019880434309098137830916973445340520724855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (325693326936413180015719297172603019880434309098137830916973445340520724855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325693326936413180015719297172603019880434309098137830916973445340520724855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66666888655045580749896702442105955861492526795428098712470105334059800736 : Int) * 325693326936413180015719297172603019880434309098137830916973445340520724855 = (66666888655045580749896702442105955861492526795428098712470105334059800736 : Int) * 325693326936413180015719297172603019880434309098137830916973445340520724855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH3)) = q11EdgeS004G013082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P03LogY ^ 2) 2 3 q11EdgeS004G013082P03LogH3 q11EdgeS004G013082P03LogH2 q11EdgeS004G013082P03LogH3_exact hBridge32
theorem q11EdgeS004G013082P03LogH1_exact : hsum (q11EdgeS004G013082P03LogY ^ 2) 1 5 = q11EdgeS004G013082P03LogH1 := by
  have hBridge1 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt2 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge6 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge8 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P03LogH1 = N3.frac (96282455644005320219146385690449619193348050068838020983940695646927313785395367191004589977601509) (283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P03LogH2 = N3.frac (66666888655045580749896702442105955861492526795428098712470105334059800736) (325693326936413180015719297172603019880434309098137830916973445340520724855) := rfl
  have hInt19 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (325693326936413180015719297172603019880434309098137830916973445340520724855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27855764590671882913129 : Int) * (66666888655045580749896702442105955861492526795428098712470105334059800736 : Int) * (283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 : Int) = (1857057156367483756447756915623099811117299510551612897743024673599669306815498318862796938262944 : Int) * 869763584435425076610409 * 325693326936413180015719297172603019880434309098137830916973445340520724855 := rfl
  have hBridge23 : ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH2) = N3.frac (1857057156367483756447756915623099811117299510551612897743024673599669306815498318862796938262944) (283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 + (1857057156367483756447756915623099811117299510551612897743024673599669306815498318862796938262944 : Int) * 3) * (283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 : Int) = (96282455644005320219146385690449619193348050068838020983940695646927313785395367191004589977601509 : Int) * 3 * 283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH2)) = N3.frac (96282455644005320219146385690449619193348050068838020983940695646927313785395367191004589977601509) (283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96282455644005320219146385690449619193348050068838020983940695646927313785395367191004589977601509 : Int) * 283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 = (96282455644005320219146385690449619193348050068838020983940695646927313785395367191004589977601509 : Int) * 283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH2)) = q11EdgeS004G013082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P03LogY ^ 2) 1 4 q11EdgeS004G013082P03LogH2 q11EdgeS004G013082P03LogH1 q11EdgeS004G013082P03LogH2_exact hBridge32
theorem q11EdgeS004G013082P03LogH0_exact : hsum (q11EdgeS004G013082P03LogY ^ 2) 0 6 = q11EdgeS004G013082P03LogH0 := by
  have hBridge1 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt2 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge6 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge8 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P03LogH0 = N3.frac (249065340569684971700265651181152788340409984370495217635863772206325082243282834496259056296656444738578203615343888680916) (246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P03LogH1 = N3.frac (96282455644005320219146385690449619193348050068838020983940695646927313785395367191004589977601509) (283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695) := rfl
  have hInt19 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27855764590671882913129 : Int) * (96282455644005320219146385690449619193348050068838020983940695646927313785395367191004589977601509 : Int) * (246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 : Int) = (2682021418631219581513416952856923761804439666830520606349194826984370315164467421373083543668853801210927408727226311661 : Int) * 869763584435425076610409 * 283276195462913509388095886324479558146692251674859224258593012919982933435739606616425379118015695 := rfl
  have hBridge23 : ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH1) = N3.frac (2682021418631219581513416952856923761804439666830520606349194826984370315164467421373083543668853801210927408727226311661) (246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 + (2682021418631219581513416952856923761804439666830520606349194826984370315164467421373083543668853801210927408727226311661 : Int) * 1) * (246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 : Int) = (249065340569684971700265651181152788340409984370495217635863772206325082243282834496259056296656444738578203615343888680916 : Int) * 1 * 246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH1)) = N3.frac (249065340569684971700265651181152788340409984370495217635863772206325082243282834496259056296656444738578203615343888680916) (246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249065340569684971700265651181152788340409984370495217635863772206325082243282834496259056296656444738578203615343888680916 : Int) * 246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 = (249065340569684971700265651181152788340409984370495217635863772206325082243282834496259056296656444738578203615343888680916 : Int) * 246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P03LogY ^ 2) * q11EdgeS004G013082P03LogH1)) = q11EdgeS004G013082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P03LogY ^ 2) 0 5 q11EdgeS004G013082P03LogH1 q11EdgeS004G013082P03LogH0 q11EdgeS004G013082P03LogH1_exact hBridge32
theorem q11EdgeS004G013082P03LogP0_exact : (q11EdgeS004G013082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P03LogP0 := by
  have hBridge1 : q11EdgeS004G013082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082P03LogP1_exact : (q11EdgeS004G013082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P03LogP1 := by
  have hBridge1 : q11EdgeS004G013082P03LogP1 = N3.frac (27855764590671882913129) (869763584435425076610409) := rfl
  have hBridge2 : q11EdgeS004G013082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt4 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge8 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge10 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27855764590671882913129 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 1 * 869763584435425076610409 := rfl
  have hBridge15 : (q11EdgeS004G013082P03LogP0 * (q11EdgeS004G013082P03LogY ^ 2)) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27855764590671882913129 : Int) * 869763584435425076610409 = (27855764590671882913129 : Int) * 869763584435425076610409 := rfl
  have hBridge19 : (q11EdgeS004G013082P03LogP0 * (q11EdgeS004G013082P03LogY ^ 2)) = q11EdgeS004G013082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P03LogY ^ 2) 0 q11EdgeS004G013082P03LogP0 q11EdgeS004G013082P03LogP1 q11EdgeS004G013082P03LogP0_exact hBridge19
theorem q11EdgeS004G013082P03LogP2_exact : (q11EdgeS004G013082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P03LogP2 := by
  have hBridge1 : q11EdgeS004G013082P03LogP2 = N3.frac (775943620930929492620781115253174711360570641) (756488692809958806581882804432892546804767147281) := rfl
  have hBridge2 : q11EdgeS004G013082P03LogP1 = N3.frac (27855764590671882913129) (869763584435425076610409) := rfl
  have hBridge3 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt4 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge8 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge10 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge9.trans hBridge8
  have hInt11 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (756488692809958806581882804432892546804767147281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27855764590671882913129 : Int) * (27855764590671882913129 : Int) * (756488692809958806581882804432892546804767147281 : Int) = (775943620930929492620781115253174711360570641 : Int) * 869763584435425076610409 * 869763584435425076610409 := rfl
  have hBridge15 : (q11EdgeS004G013082P03LogP1 * (q11EdgeS004G013082P03LogY ^ 2)) = N3.frac (775943620930929492620781115253174711360570641) (756488692809958806581882804432892546804767147281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (756488692809958806581882804432892546804767147281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (756488692809958806581882804432892546804767147281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (775943620930929492620781115253174711360570641 : Int) * 756488692809958806581882804432892546804767147281 = (775943620930929492620781115253174711360570641 : Int) * 756488692809958806581882804432892546804767147281 := rfl
  have hBridge19 : (q11EdgeS004G013082P03LogP1 * (q11EdgeS004G013082P03LogY ^ 2)) = q11EdgeS004G013082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P03LogY ^ 2) 1 q11EdgeS004G013082P03LogP1 q11EdgeS004G013082P03LogP2 q11EdgeS004G013082P03LogP1_exact hBridge19
theorem q11EdgeS004G013082P03LogP3_exact : (q11EdgeS004G013082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P03LogP3 := by
  have hBridge1 : q11EdgeS004G013082P03LogP3 = N3.frac (21614502840285511856787558294809845334401026905195936123382870845689) (657966317043258949526705650853743474505927897167955213973683727960647929) := rfl
  have hBridge2 : q11EdgeS004G013082P03LogP2 = N3.frac (775943620930929492620781115253174711360570641) (756488692809958806581882804432892546804767147281) := rfl
  have hBridge3 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt4 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge8 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge10 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge9.trans hBridge8
  have hInt11 : (756488692809958806581882804432892546804767147281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (657966317043258949526705650853743474505927897167955213973683727960647929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (775943620930929492620781115253174711360570641 : Int) * (27855764590671882913129 : Int) * (657966317043258949526705650853743474505927897167955213973683727960647929 : Int) = (21614502840285511856787558294809845334401026905195936123382870845689 : Int) * 756488692809958806581882804432892546804767147281 * 869763584435425076610409 := rfl
  have hBridge15 : (q11EdgeS004G013082P03LogP2 * (q11EdgeS004G013082P03LogY ^ 2)) = N3.frac (21614502840285511856787558294809845334401026905195936123382870845689) (657966317043258949526705650853743474505927897167955213973683727960647929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (657966317043258949526705650853743474505927897167955213973683727960647929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (657966317043258949526705650853743474505927897167955213973683727960647929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21614502840285511856787558294809845334401026905195936123382870845689 : Int) * 657966317043258949526705650853743474505927897167955213973683727960647929 = (21614502840285511856787558294809845334401026905195936123382870845689 : Int) * 657966317043258949526705650853743474505927897167955213973683727960647929 := rfl
  have hBridge19 : (q11EdgeS004G013082P03LogP2 * (q11EdgeS004G013082P03LogY ^ 2)) = q11EdgeS004G013082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P03LogY ^ 2) 2 q11EdgeS004G013082P03LogP2 q11EdgeS004G013082P03LogP3 q11EdgeS004G013082P03LogP2_exact hBridge19
theorem q11EdgeS004G013082P03LogP4_exact : (q11EdgeS004G013082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P03LogP4 := by
  have hBridge1 : q11EdgeS004G013082P03LogP4 = N3.frac (602088502863402001804494091825556164968184580809781535593022597584997686790530689151150881) (572275142349320220986052295605009208377156063989614594461804066505016027142908296194798745692961) := rfl
  have hBridge2 : q11EdgeS004G013082P03LogP3 = N3.frac (21614502840285511856787558294809845334401026905195936123382870845689) (657966317043258949526705650853743474505927897167955213973683727960647929) := rfl
  have hBridge3 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt4 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge8 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge10 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge9.trans hBridge8
  have hInt11 : (657966317043258949526705650853743474505927897167955213973683727960647929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (572275142349320220986052295605009208377156063989614594461804066505016027142908296194798745692961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21614502840285511856787558294809845334401026905195936123382870845689 : Int) * (27855764590671882913129 : Int) * (572275142349320220986052295605009208377156063989614594461804066505016027142908296194798745692961 : Int) = (602088502863402001804494091825556164968184580809781535593022597584997686790530689151150881 : Int) * 657966317043258949526705650853743474505927897167955213973683727960647929 * 869763584435425076610409 := rfl
  have hBridge15 : (q11EdgeS004G013082P03LogP3 * (q11EdgeS004G013082P03LogY ^ 2)) = N3.frac (602088502863402001804494091825556164968184580809781535593022597584997686790530689151150881) (572275142349320220986052295605009208377156063989614594461804066505016027142908296194798745692961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (572275142349320220986052295605009208377156063989614594461804066505016027142908296194798745692961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (572275142349320220986052295605009208377156063989614594461804066505016027142908296194798745692961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (602088502863402001804494091825556164968184580809781535593022597584997686790530689151150881 : Int) * 572275142349320220986052295605009208377156063989614594461804066505016027142908296194798745692961 = (602088502863402001804494091825556164968184580809781535593022597584997686790530689151150881 : Int) * 572275142349320220986052295605009208377156063989614594461804066505016027142908296194798745692961 := rfl
  have hBridge19 : (q11EdgeS004G013082P03LogP3 * (q11EdgeS004G013082P03LogY ^ 2)) = q11EdgeS004G013082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P03LogY ^ 2) 3 q11EdgeS004G013082P03LogP3 q11EdgeS004G013082P03LogP4 q11EdgeS004G013082P03LogP3_exact hBridge19
theorem q11EdgeS004G013082P03LogP5_exact : (q11EdgeS004G013082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P03LogP5 := by
  have hBridge1 : q11EdgeS004G013082P03LogP5 = N3.frac (16771635598513000066066083420870349482316778424514535178564999252830313102363310444152473950545855000129294816649) (497744079093037883068186331774335079956778878189221610160635509857253963491148216312900955056540587752257123649730631049) := rfl
  have hBridge2 : q11EdgeS004G013082P03LogP4 = N3.frac (602088502863402001804494091825556164968184580809781535593022597584997686790530689151150881) (572275142349320220986052295605009208377156063989614594461804066505016027142908296194798745692961) := rfl
  have hBridge3 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt4 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge8 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge10 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge9.trans hBridge8
  have hInt11 : (572275142349320220986052295605009208377156063989614594461804066505016027142908296194798745692961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (497744079093037883068186331774335079956778878189221610160635509857253963491148216312900955056540587752257123649730631049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602088502863402001804494091825556164968184580809781535593022597584997686790530689151150881 : Int) * (27855764590671882913129 : Int) * (497744079093037883068186331774335079956778878189221610160635509857253963491148216312900955056540587752257123649730631049 : Int) = (16771635598513000066066083420870349482316778424514535178564999252830313102363310444152473950545855000129294816649 : Int) * 572275142349320220986052295605009208377156063989614594461804066505016027142908296194798745692961 * 869763584435425076610409 := rfl
  have hBridge15 : (q11EdgeS004G013082P03LogP4 * (q11EdgeS004G013082P03LogY ^ 2)) = N3.frac (16771635598513000066066083420870349482316778424514535178564999252830313102363310444152473950545855000129294816649) (497744079093037883068186331774335079956778878189221610160635509857253963491148216312900955056540587752257123649730631049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (497744079093037883068186331774335079956778878189221610160635509857253963491148216312900955056540587752257123649730631049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (497744079093037883068186331774335079956778878189221610160635509857253963491148216312900955056540587752257123649730631049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16771635598513000066066083420870349482316778424514535178564999252830313102363310444152473950545855000129294816649 : Int) * 497744079093037883068186331774335079956778878189221610160635509857253963491148216312900955056540587752257123649730631049 = (16771635598513000066066083420870349482316778424514535178564999252830313102363310444152473950545855000129294816649 : Int) * 497744079093037883068186331774335079956778878189221610160635509857253963491148216312900955056540587752257123649730631049 := rfl
  have hBridge19 : (q11EdgeS004G013082P03LogP4 * (q11EdgeS004G013082P03LogY ^ 2)) = q11EdgeS004G013082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P03LogY ^ 2) 4 q11EdgeS004G013082P03LogP4 q11EdgeS004G013082P03LogP5 q11EdgeS004G013082P03LogP4_exact hBridge19
theorem q11EdgeS004G013082P03LogP6_exact : (q11EdgeS004G013082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P03LogP6 := by
  have hBridge1 : q11EdgeS004G013082P03LogP6 = N3.frac (467186733032710459278858221100032197678282447767267291127237474123744694891294287550932695028257993945221092112464657931972610049884721) (432919674363470352396622157184805066220904179821043439395639157012754198608703142036406972122977293952177988749339985161752795609947209491989041) := rfl
  have hBridge2 : q11EdgeS004G013082P03LogP5 = N3.frac (16771635598513000066066083420870349482316778424514535178564999252830313102363310444152473950545855000129294816649) (497744079093037883068186331774335079956778878189221610160635509857253963491148216312900955056540587752257123649730631049) := rfl
  have hBridge3 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hInt4 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge8 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge10 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge9.trans hBridge8
  have hInt11 : (497744079093037883068186331774335079956778878189221610160635509857253963491148216312900955056540587752257123649730631049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432919674363470352396622157184805066220904179821043439395639157012754198608703142036406972122977293952177988749339985161752795609947209491989041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16771635598513000066066083420870349482316778424514535178564999252830313102363310444152473950545855000129294816649 : Int) * (27855764590671882913129 : Int) * (432919674363470352396622157184805066220904179821043439395639157012754198608703142036406972122977293952177988749339985161752795609947209491989041 : Int) = (467186733032710459278858221100032197678282447767267291127237474123744694891294287550932695028257993945221092112464657931972610049884721 : Int) * 497744079093037883068186331774335079956778878189221610160635509857253963491148216312900955056540587752257123649730631049 * 869763584435425076610409 := rfl
  have hBridge15 : (q11EdgeS004G013082P03LogP5 * (q11EdgeS004G013082P03LogY ^ 2)) = N3.frac (467186733032710459278858221100032197678282447767267291127237474123744694891294287550932695028257993945221092112464657931972610049884721) (432919674363470352396622157184805066220904179821043439395639157012754198608703142036406972122977293952177988749339985161752795609947209491989041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432919674363470352396622157184805066220904179821043439395639157012754198608703142036406972122977293952177988749339985161752795609947209491989041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432919674363470352396622157184805066220904179821043439395639157012754198608703142036406972122977293952177988749339985161752795609947209491989041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (467186733032710459278858221100032197678282447767267291127237474123744694891294287550932695028257993945221092112464657931972610049884721 : Int) * 432919674363470352396622157184805066220904179821043439395639157012754198608703142036406972122977293952177988749339985161752795609947209491989041 = (467186733032710459278858221100032197678282447767267291127237474123744694891294287550932695028257993945221092112464657931972610049884721 : Int) * 432919674363470352396622157184805066220904179821043439395639157012754198608703142036406972122977293952177988749339985161752795609947209491989041 := rfl
  have hBridge19 : (q11EdgeS004G013082P03LogP5 * (q11EdgeS004G013082P03LogY ^ 2)) = q11EdgeS004G013082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P03LogY ^ 2) 5 q11EdgeS004G013082P03LogP5 q11EdgeS004G013082P03LogP6 q11EdgeS004G013082P03LogP5_exact hBridge19
def q11EdgeS004G013082P03LogPositive : QI := ⟨((281606203275 : Rat) / 274877906944), ((281606203495 : Rat) / 274877906944)⟩
theorem q11EdgeS004G013082P03LogPositive_exact : logPos q11EdgeS004G013082P03LogArgument q11EdgeS004G013082P03LogK = q11EdgeS004G013082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082P03LogArgument q11EdgeS004G013082P03LogK q11EdgeS004G013082P03LogDown q11EdgeS004G013082P03LogUp q11EdgeS004G013082P03LogY q11EdgeS004G013082P03LogH0 q11EdgeS004G013082P03LogP6 q11EdgeS004G013082P03LogPositive
    q11EdgeS004G013082P03LogDown_exact q11EdgeS004G013082P03LogUp_exact q11EdgeS004G013082P03LogY_exact q11EdgeS004G013082P03LogH0_exact q11EdgeS004G013082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P03LogDown = N3.frac (382855350765) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G013082P03LogUp = N3.frac (765710701531) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082P03LogY = N3.frac (-166900463123) (932611164653) := rfl
  have hBridge7 : q11EdgeS004G013082P03LogH0 = N3.frac (249065340569684971700265651181152788340409984370495217635863772206325082243282834496259056296656444738578203615343888680916) (246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255) := rfl
  have hBridge8 : q11EdgeS004G013082P03LogP6 = N3.frac (467186733032710459278858221100032197678282447767267291127237474123744694891294287550932695028257993945221092112464657931972610049884721) (432919674363470352396622157184805066220904179821043439395639157012754198608703142036406972122977293952177988749339985161752795609947209491989041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (382855350765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382855350764 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (932611164653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 932611164652 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-166900463123 : Int) * 1 < (0 : Int) * 932611164653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166900463122 rfl
  have hBridge16 : q11EdgeS004G013082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G013082P03LogY) = N3.frac (166900463123) (932611164653) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-166900463123) (932611164653))
  have hInt18 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-166900463123 : Int) * (249065340569684971700265651181152788340409984370495217635863772206325082243282834496259056296656444738578203615343888680916 : Int) * (229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515 : Int) = (-41569120688968142430987485924263572343037220967128843440282340755373431736294968833301796906894889903291358847954287969752637971860668 : Int) * 932611164653 * 246383319151053752118752234228295864578605544703664697029514577379340711928118367074885972752987590937367276206616662369255 := rfl
  have hBridge22 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogH0) = N3.frac (-41569120688968142430987485924263572343037220967128843440282340755373431736294968833301796906894889903291358847954287969752637971860668) (229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-41569120688968142430987485924263572343037220967128843440282340755373431736294968833301796906894889903291358847954287969752637971860668 : Int) * (229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515 : Int) = (-83138241377936284861974971848527144686074441934257686880564681510746863472589937666603593813789779806582717695908575939505275943721336 : Int) * 1 * 229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogH0)) = N3.frac (-83138241377936284861974971848527144686074441934257686880564681510746863472589937666603593813789779806582717695908575939505275943721336) (229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (432919674363470352396622157184805066220904179821043439395639157012754198608703142036406972122977293952177988749339985161752795609947209491989041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (403745721709313591787450119795306284563052236517619063132471856670995825539678309516513988399099158054615047373473094446764013304671532556171276000522567773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166900463123 : Int) * (467186733032710459278858221100032197678282447767267291127237474123744694891294287550932695028257993945221092112464657931972610049884721 : Int) * (403745721709313591787450119795306284563052236517619063132471856670995825539678309516513988399099158054615047373473094446764013304671532556171276000522567773 : Int) = (77973682108080737961607469704251304302716825891558968209265603150853718188371348733135000250818778761384330166198193809816004046276844067661643683 : Int) * 932611164653 * 432919674363470352396622157184805066220904179821043439395639157012754198608703142036406972122977293952177988749339985161752795609947209491989041 := rfl
  have hBridge32 : ((-q11EdgeS004G013082P03LogY) * q11EdgeS004G013082P03LogP6) = N3.frac (77973682108080737961607469704251304302716825891558968209265603150853718188371348733135000250818778761384330166198193809816004046276844067661643683) (403745721709313591787450119795306284563052236517619063132471856670995825539678309516513988399099158054615047373473094446764013304671532556171276000522567773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (932611164653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-166900463123 : Int) * (-166900463123 : Int) * (869763584435425076610409 : Int) = (27855764590671882913129 : Int) * 932611164653 * 932611164653 := rfl
  have hBridge37 : (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) = N3.frac (27855764590671882913129) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G013082P03LogY ^ 2) = (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogY) := pow_two q11EdgeS004G013082P03LogY
  have hBridge39 : (q11EdgeS004G013082P03LogY ^ 2) = N3.frac (27855764590671882913129) (869763584435425076610409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 869763584435425076610409 - (27855764590671882913129 : Int) * 1) * (869763584435425076610409 : Int) = (841907819844753193697280 : Int) * 1 * 869763584435425076610409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G013082P03LogY ^ 2)) = N3.frac (841907819844753193697280) (869763584435425076610409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (403745721709313591787450119795306284563052236517619063132471856670995825539678309516513988399099158054615047373473094446764013304671532556171276000522567773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (869763584435425076610409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (390815028840945336739709381947251238187156871992378573735583882275995899392498047372429665652723068296944393498993358039491250045167509908565156971056988160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (841907819844753193697280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (77973682108080737961607469704251304302716825891558968209265603150853718188371348733135000250818778761384330166198193809816004046276844067661643683 : Int) * 869763584435425076610409 * (390815028840945336739709381947251238187156871992378573735583882275995899392498047372429665652723068296944393498993358039491250045167509908565156971056988160 : Int) = (77973682108080737961607469704251304302716825891558968209265603150853718188371348733135000250818778761384330166198193809816004046276844067661643683 : Int) * 403745721709313591787450119795306284563052236517619063132471856670995825539678309516513988399099158054615047373473094446764013304671532556171276000522567773 * (841907819844753193697280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G013082P03LogY) * q11EdgeS004G013082P03LogP6) / ((1 : Rat) - (q11EdgeS004G013082P03LogY ^ 2))) = N3.frac (77973682108080737961607469704251304302716825891558968209265603150853718188371348733135000250818778761384330166198193809816004046276844067661643683) (390815028840945336739709381947251238187156871992378573735583882275995899392498047372429665652723068296944393498993358039491250045167509908565156971056988160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (390815028840945336739709381947251238187156871992378573735583882275995899392498047372429665652723068296944393498993358039491250045167509908565156971056988160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (195407514420472668369854690973625619093578435996189286867791941137997949696249023686214832826361534148472196749496679019745625022583754954282578485528494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (77973682108080737961607469704251304302716825891558968209265603150853718188371348733135000250818778761384330166198193809816004046276844067661643683 : Int) * (195407514420472668369854690973625619093578435996189286867791941137997949696249023686214832826361534148472196749496679019745625022583754954282578485528494080 : Int) = (77973682108080737961607469704251304302716825891558968209265603150853718188371348733135000250818778761384330166198193809816004046276844067661643683 : Int) * 1 * 390815028840945336739709381947251238187156871992378573735583882275995899392498047372429665652723068296944393498993358039491250045167509908565156971056988160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G013082P03LogY) * q11EdgeS004G013082P03LogP6) / ((1 : Rat) - (q11EdgeS004G013082P03LogY ^ 2)))) = N3.frac (77973682108080737961607469704251304302716825891558968209265603150853718188371348733135000250818778761384330166198193809816004046276844067661643683) (195407514420472668369854690973625619093578435996189286867791941137997949696249023686214832826361534148472196749496679019745625022583754954282578485528494080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G013082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G013082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G013082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G013082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((765710701531 : Int) * 549755813888 - (382855350765 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G013082P03LogUp - q11EdgeS004G013082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (765710701530 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (382855350765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (765710701530 : Int) = (1 : Int) * 1099511627776 * (382855350765 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G013082P03LogUp - q11EdgeS004G013082P03LogDown) / q11EdgeS004G013082P03LogDown) = N3.frac (1) (765710701530) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (195407514420472668369854690973625619093578435996189286867791941137997949696249023686214832826361534148472196749496679019745625022583754954282578485528494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1289689595175119611241040960425929086017617677574849293327426811510786467995243556329017896653986125379916498546678081530321125149052782698265018004488060928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-83138241377936284861974971848527144686074441934257686880564681510746863472589937666603593813789779806582717695908575939505275943721336 : Int) * 195407514420472668369854690973625619093578435996189286867791941137997949696249023686214832826361534148472196749496679019745625022583754954282578485528494080 - (77973682108080737961607469704251304302716825891558968209265603150853718188371348733135000250818778761384330166198193809816004046276844067661643683 : Int) * 229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515) * (1289689595175119611241040960425929086017617677574849293327426811510786467995243556329017896653986125379916498546678081530321125149052782698265018004488060928 : Int) = (-466631570809460883456633496661930774772303270209853753897385113169239255093038397104952045578901086436028043260550614086208964243150861774954568834992589415 : Int) * 229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515 * 195407514420472668369854690973625619093578435996189286867791941137997949696249023686214832826361534148472196749496679019745625022583754954282578485528494080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P03LogY) * q11EdgeS004G013082P03LogP6) / ((1 : Rat) - (q11EdgeS004G013082P03LogY ^ 2))))) = N3.frac (-466631570809460883456633496661930774772303270209853753897385113169239255093038397104952045578901086436028043260550614086208964243150861774954568834992589415) (1289689595175119611241040960425929086017617677574849293327426811510786467995243556329017896653986125379916498546678081530321125149052782698265018004488060928) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G013082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1289689595175119611241040960425929086017617677574849293327426811510786467995243556329017896653986125379916498546678081530321125149052782698265018004488060928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (614971921527442746754188995564426939972695196902680060065949826960938676831838396229275654150956213655431985162104645505104601454283133839733609201664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-466631570809460883456633496661930774772303270209853753897385113169239255093038397104952045578901086436028043260550614086208964243150861774954568834992589415 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1289689595175119611241040960425929086017617677574849293327426811510786467995243556329017896653986125379916498546678081530321125149052782698265018004488060928) * (614971921527442746754188995564426939972695196902680060065949826960938676831838396229275654150956213655431985162104645505104601454283133839733609201664000000000000000000000 : Int) = (630024834907914125812840380353077306196026995281280601910652240943759300032017890915648560789793748994682615218268398278990344476609421157775730473908139919282461367617901 : Int) * 1289689595175119611241040960425929086017617677574849293327426811510786467995243556329017896653986125379916498546678081530321125149052782698265018004488060928 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P03LogY) * q11EdgeS004G013082P03LogP6) / ((1 : Rat) - (q11EdgeS004G013082P03LogY ^ 2))))) + ((q11EdgeS004G013082P03LogK : Rat) * L2.lo)) = N3.frac (630024834907914125812840380353077306196026995281280601910652240943759300032017890915648560789793748994682615218268398278990344476609421157775730473908139919282461367617901) (614971921527442746754188995564426939972695196902680060065949826960938676831838396229275654150956213655431985162104645505104601454283133839733609201664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (195407514420472668369854690973625619093578435996189286867791941137997949696249023686214832826361534148472196749496679019745625022583754954282578485528494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6448447975875598056205204802129645430088088387874246466637134057553932339976217781645089483269930626899582492733390407651605625745263913491325090022440304640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-83138241377936284861974971848527144686074441934257686880564681510746863472589937666603593813789779806582717695908575939505275943721336 : Int) * 195407514420472668369854690973625619093578435996189286867791941137997949696249023686214832826361534148472196749496679019745625022583754954282578485528494080 + (77973682108080737961607469704251304302716825891558968209265603150853718188371348733135000250818778761384330166198193809816004046276844067661643683 : Int) * 229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515) * (6448447975875598056205204802129645430088088387874246466637134057553932339976217781645089483269930626899582492733390407651605625745263913491325090022440304640 : Int) = (-2333157848901041398149838777843560873380930267069958260644033664034666467508846585092251211507595415626100818051387279461964029767898041820501135709294463997 : Int) * 229779834224536038995675087524796856952116886112768188853895979524988029932580639536549975916336581869354843440663101356906583889943515 * 195407514420472668369854690973625619093578435996189286867791941137997949696249023686214832826361534148472196749496679019745625022583754954282578485528494080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P03LogY) * q11EdgeS004G013082P03LogP6) / ((1 : Rat) - (q11EdgeS004G013082P03LogY ^ 2))))) = N3.frac (-2333157848901041398149838777843560873380930267069958260644033664034666467508846585092251211507595415626100818051387279461964029767898041820501135709294463997) (6448447975875598056205204802129645430088088387874246466637134057553932339976217781645089483269930626899582492733390407651605625745263913491325090022440304640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6448447975875598056205204802129645430088088387874246466637134057553932339976217781645089483269930626899582492733390407651605625745263913491325090022440304640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (765710701530 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6448447975875598056205204802129645430088088387874246466637134057553932339976217781645089483269930626899582492733390407651605625745263913491325090022440304640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2333157848901041398149838777843560873380930267069958260644033664034666467508846585092251211507595415626100818051387279461964029767898041820501135709294463997 : Int) * 765710701530 + (1 : Int) * 6448447975875598056205204802129645430088088387874246466637134057553932339976217781645089483269930626899582492733390407651605625745263913491325090022440304640) * (6448447975875598056205204802129645430088088387874246466637134057553932339976217781645089483269930626899582492733390407651605625745263913491325090022440304640 : Int) = (-2333157848892619878164561476013077202457316911638253238659404792020529849232616533223648306490488243417202656973991605032550925666506280740741025968816294909 : Int) * 6448447975875598056205204802129645430088088387874246466637134057553932339976217781645089483269930626899582492733390407651605625745263913491325090022440304640 * 765710701530 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P03LogY) * q11EdgeS004G013082P03LogP6) / ((1 : Rat) - (q11EdgeS004G013082P03LogY ^ 2))))) + ((q11EdgeS004G013082P03LogUp - q11EdgeS004G013082P03LogDown) / q11EdgeS004G013082P03LogDown)) = N3.frac (-2333157848892619878164561476013077202457316911638253238659404792020529849232616533223648306490488243417202656973991605032550925666506280740741025968816294909) (6448447975875598056205204802129645430088088387874246466637134057553932339976217781645089483269930626899582492733390407651605625745263913491325090022440304640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G013082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6448447975875598056205204802129645430088088387874246466637134057553932339976217781645089483269930626899582492733390407651605625745263913491325090022440304640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (614971921527442746754188995564426939972695196902680060065949826960938676831838396229275654150956213655431985162104645505104601454283133839733609201664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2333157848892619878164561476013077202457316911638253238659404792020529849232616533223648306490488243417202656973991605032550925666506280740741025968816294909 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6448447975875598056205204802129645430088088387874246466637134057553932339976217781645089483269930626899582492733390407651605625745263913491325090022440304640) * (614971921527442746754188995564426939972695196902680060065949826960938676831838396229275654150956213655431985162104645505104601454283133839733609201664000000000000000000000 : Int) = (630024835399503151227450566286030937360254466538993425939401416072831004816969074274434169661632282808753101124421250018138776305557900709981295874760074351596633175864979 : Int) * 6448447975875598056205204802129645430088088387874246466637134057553932339976217781645089483269930626899582492733390407651605625745263913491325090022440304640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P03LogY) * q11EdgeS004G013082P03LogP6) / ((1 : Rat) - (q11EdgeS004G013082P03LogY ^ 2))))) + ((q11EdgeS004G013082P03LogUp - q11EdgeS004G013082P03LogDown) / q11EdgeS004G013082P03LogDown)) + ((q11EdgeS004G013082P03LogK : Rat) * L2.hi)) = N3.frac (630024835399503151227450566286030937360254466538993425939401416072831004816969074274434169661632282808753101124421250018138776305557900709981295874760074351596633175864979) (614971921527442746754188995564426939972695196902680060065949826960938676831838396229275654150956213655431985162104645505104601454283133839733609201664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (614971921527442746754188995564426939972695196902680060065949826960938676831838396229275654150956213655431985162104645505104601454283133839733609201664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1126424813100 : Int) * 614971921527442746754188995564426939972695196902680060065949826960938676831838396229275654150956213655431985162104645505104601454283133839733609201664000000000000000000000 ≤ (630024834907914125812840380353077306196026995281280601910652240943759300032017890915648560789793748994682615218268398278990344476609421157775730473908139919282461367617901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608765003762214753338653679010705851390020039709993645482252396077494556653578709366720971349404141141257608063744848172928184658911834141375409948224348237393464106418176 rfl
  have hInt115 : (630024834907914125812840380353077306196026995281280601910652240943759300032017890915648560789793748994682615218268398278990344476609421157775730473908139919282461367617901 : Int) * 1099511627776 < ((1126424813100 : Int)+1) * 614971921527442746754188995564426939972695196902680060065949826960938676831838396229275654150956213655431985162104645505104601454283133839733609201664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6206917765227993415535316553721088582675157192686414583697430883444120178259686862554682801552072514174377098359797332176416795371299698358199253439651762606535893581823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P03LogY) * q11EdgeS004G013082P03LogP6) / ((1 : Rat) - (q11EdgeS004G013082P03LogY ^ 2))))) + ((q11EdgeS004G013082P03LogK : Rat) * L2.lo))) = N3.frac (1126424813100) 1099511627776 := root129_rdn_cert (1126424813100 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (614971921527442746754188995564426939972695196902680060065949826960938676831838396229275654150956213655431985162104645505104601454283133839733609201664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1126424813980 : Int)-1) * 614971921527442746754188995564426939972695196902680060065949826960938676831838396229275654150956213655431985162104645505104601454283133839733609201664000000000000000000000 < (630024835399503151227450566286030937360254466538993425939401416072831004816969074274434169661632282808753101124421250018138776305557900709981295874760074351596633175864979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556295511575519184058390778789094519495023104854072614895279525337401264983436265111874252408750029089931040149246273510895057229829973872669286517745887756467537082056703 rfl
  have hInt119 : (630024835399503151227450566286030937360254466538993425939401416072831004816969074274434169661632282808753101124421250018138776305557900709981295874760074351596633175864979 : Int) * 1099511627776 ≤ (1126424813980 : Int) * 614971921527442746754188995564426939972695196902680060065949826960938676831838396229275654150956213655431985162104645505104601454283133839733609201664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58676409951923562695798216775332420477672092048607445170670301623537411848402131117401401742206184565500945012858371994209544224453159967064322683918112243532462917943296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P03LogY) * q11EdgeS004G013082P03LogP6) / ((1 : Rat) - (q11EdgeS004G013082P03LogY ^ 2))))) + ((q11EdgeS004G013082P03LogUp - q11EdgeS004G013082P03LogDown) / q11EdgeS004G013082P03LogDown)) + ((q11EdgeS004G013082P03LogK : Rat) * L2.hi))) = N3.frac (1126424813980) 1099511627776 := root129_rup_cert (1126424813980 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G013082P03LogPositive.lo = N3.frac (281606203275) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G013082P03LogPositive.hi = N3.frac (281606203495) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1126424813100 : Int) * 274877906944 = (281606203275 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082P03LogY) * q11EdgeS004G013082P03LogP6) / ((1 : Rat) - (q11EdgeS004G013082P03LogY ^ 2))))) + ((q11EdgeS004G013082P03LogK : Rat) * L2.lo))) = q11EdgeS004G013082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1126424813980 : Int) * 274877906944 = (281606203495 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G013082P03LogY * q11EdgeS004G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082P03LogY) * q11EdgeS004G013082P03LogP6) / ((1 : Rat) - (q11EdgeS004G013082P03LogY ^ 2))))) + ((q11EdgeS004G013082P03LogUp - q11EdgeS004G013082P03LogDown) / q11EdgeS004G013082P03LogDown)) + ((q11EdgeS004G013082P03LogK : Rat) * L2.hi))) = q11EdgeS004G013082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G013082P03LogValue : QI := ⟨((281606203275 : Rat) / 274877906944), ((281606203495 : Rat) / 274877906944)⟩
theorem q11EdgeS004G013082P03LogValue_exact : logI q11EdgeS004G013082P03LogArgument = q11EdgeS004G013082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082P03LogArgument q11EdgeS004G013082P03LogK q11EdgeS004G013082P03LogPositive q11EdgeS004G013082P03LogValue q11EdgeS004G013082P03LogK_exact q11EdgeS004G013082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P03LogArgument = N3.frac (5420972841694843191238420770932722773867361) (1946042631174068404192785997189850626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1946042631174068404192785997189850626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1946042631174068404192785997189850626562499 rfl
  have hInt7 : (0 : Int) * 1946042631174068404192785997189850626562500 < (5420972841694843191238420770932722773867361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5420972841694843191238420770932722773867360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P03LogPositive.lo = N3.frac (281606203275) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G013082P03LogPositive.hi = N3.frac (281606203495) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G013082P03LogValue.lo = N3.frac (281606203275) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G013082P03LogValue.hi = N3.frac (281606203495) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (281606203275 : Int) * 274877906944 = (281606203275 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G013082P03LogPositive.lo = q11EdgeS004G013082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (281606203495 : Int) * 274877906944 = (281606203495 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G013082P03LogPositive.hi = q11EdgeS004G013082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082P03AtanMagnitude : Rat := ((2114341101198860097231 : Rat) / 974953614012500000000)
def q11EdgeS004G013082P03AtanReduced : Rat := ((974953614012500000000 : Rat) / 2114341101198860097231)
def q11EdgeS004G013082P03AtanRatio : Rat := ((-164433873173860097231 : Rat) / 5203635816410220194462)
def q11EdgeS004G013082P03AtanDown : Rat := ((-17372176103 : Rat) / 549755813888)
def q11EdgeS004G013082P03AtanUp : Rat := ((-34744352205 : Rat) / 1099511627776)
def q11EdgeS004G013082P03AtanIndex : Nat := 2
theorem q11EdgeS004G013082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082P03AtanArgument = q11EdgeS004G013082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082P03AtanArgument = N3.frac (2114341101198860097231) (974953614012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (974953614012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 974953614012499999999 rfl
  have hInt5 : (0 : Int) * 974953614012500000000 ≤ (2114341101198860097231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2114341101198860097231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082P03AtanMagnitude = N3.frac (2114341101198860097231) (974953614012500000000) := rfl
  have hInt8 : (974953614012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (974953614012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2114341101198860097231 : Int) * 974953614012500000000 = (2114341101198860097231 : Int) * 974953614012500000000 := rfl
  have hBridge11 : q11EdgeS004G013082P03AtanArgument = q11EdgeS004G013082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082P03AtanMagnitude = q11EdgeS004G013082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G013082P03AtanMagnitude = N3.frac (2114341101198860097231) (974953614012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (974953614012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 974953614012499999999 rfl
  have hInt5 : (1 : Int) * 974953614012500000000 < (2114341101198860097231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139387487186360097230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (974953614012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2114341101198860097231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2114341101198860097231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 974953614012500000000 * (2114341101198860097231 : Int) = (974953614012500000000 : Int) * 1 * (2114341101198860097231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082P03AtanMagnitude) = N3.frac (974953614012500000000) (2114341101198860097231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082P03AtanReduced = N3.frac (974953614012500000000) (2114341101198860097231) := rfl
  have hInt14 : (2114341101198860097231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2114341101198860097231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (974953614012500000000 : Int) * 2114341101198860097231 = (974953614012500000000 : Int) * 2114341101198860097231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082P03AtanMagnitude) = q11EdgeS004G013082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082P03AtanIndex_exact : atIdx q11EdgeS004G013082P03AtanReduced = q11EdgeS004G013082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G013082P03AtanReduced = N3.frac (974953614012500000000) (2114341101198860097231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2114341101198860097231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2114341101198860097230 rfl
  have hInt12 : (1 : Int) * 2114341101198860097231 ≤ (974953614012500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5685287810901139902769 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2114341101198860097231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2114341101198860097230 rfl
  have hInt24 : (3 : Int) * 2114341101198860097231 ≤ (974953614012500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1456605608503419708307 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2114341101198860097231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2114341101198860097230 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (974953614012500000000 : Int) * 8 < (5 : Int) * 2114341101198860097231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2772076593894300486154 rfl
  have hBridge37 : q11EdgeS004G013082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G013082P03AtanIndex]
theorem q11EdgeS004G013082P03AtanRatio_exact : (q11EdgeS004G013082P03AtanReduced - (q11EdgeS004G013082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082P03AtanReduced * ((q11EdgeS004G013082P03AtanIndex : Rat) / 4)) = q11EdgeS004G013082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G013082P03AtanReduced = N3.frac (974953614012500000000) (2114341101198860097231) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G013082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G013082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G013082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2114341101198860097231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4228682202397720194462 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((974953614012500000000 : Int) * 2 - (1 : Int) * 2114341101198860097231) * (4228682202397720194462 : Int) = (-164433873173860097231 : Int) * 2114341101198860097231 * 2 := rfl
  have hBridge16 : (q11EdgeS004G013082P03AtanReduced - ((q11EdgeS004G013082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-164433873173860097231) (4228682202397720194462) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2114341101198860097231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2114341101198860097231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (974953614012500000000 : Int) * (1 : Int) * (2114341101198860097231 : Int) = (487476807006250000000 : Int) * 2114341101198860097231 * 2 := rfl
  have hBridge22 : (q11EdgeS004G013082P03AtanReduced * ((q11EdgeS004G013082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (487476807006250000000) (2114341101198860097231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2114341101198860097231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2114341101198860097231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2114341101198860097231 + (487476807006250000000 : Int) * 1) * (2114341101198860097231 : Int) = (2601817908205110097231 : Int) * 1 * 2114341101198860097231 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082P03AtanReduced * ((q11EdgeS004G013082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2601817908205110097231) (2114341101198860097231) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4228682202397720194462 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2114341101198860097231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5203635816410220194462 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2601817908205110097231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-164433873173860097231 : Int) * 2114341101198860097231 * (5203635816410220194462 : Int) = (-164433873173860097231 : Int) * 4228682202397720194462 * (2601817908205110097231 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P03AtanReduced - ((q11EdgeS004G013082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P03AtanReduced * ((q11EdgeS004G013082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-164433873173860097231) (5203635816410220194462) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082P03AtanRatio = N3.frac (-164433873173860097231) (5203635816410220194462) := rfl
  have hInt35 : (5203635816410220194462 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5203635816410220194462 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-164433873173860097231 : Int) * 5203635816410220194462 = (-164433873173860097231 : Int) * 5203635816410220194462 := rfl
  have hBridge38 : ((q11EdgeS004G013082P03AtanReduced - ((q11EdgeS004G013082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P03AtanReduced * ((q11EdgeS004G013082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082P03AtanDown_exact : rdn q11EdgeS004G013082P03AtanRatio = q11EdgeS004G013082P03AtanDown := by
  have hBridge1 : q11EdgeS004G013082P03AtanRatio = N3.frac (-164433873173860097231) (5203635816410220194462) := rfl
  have hInt2 : 0 < (5203635816410220194462 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-34744352206 : Int) * 5203635816410220194462 ≤ (-164433873173860097231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2209790054651098394916 rfl
  have hInt4 : (-164433873173860097231 : Int) * 1099511627776 < ((-34744352206 : Int)+1) * 5203635816410220194462 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2993845761759121799545 rfl
  have hBridge5 : (rdn q11EdgeS004G013082P03AtanRatio) = N3.frac (-34744352206) 1099511627776 := root129_rdn_cert (-34744352206 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-34744352206 : Int) * 549755813888 = (-17372176103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082P03AtanRatio) = q11EdgeS004G013082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082P03AtanUp_exact : rup q11EdgeS004G013082P03AtanRatio = q11EdgeS004G013082P03AtanUp := by
  have hBridge1 : q11EdgeS004G013082P03AtanRatio = N3.frac (-164433873173860097231) (5203635816410220194462) := rfl
  have hInt2 : 0 < (5203635816410220194462 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-34744352205 : Int)-1) * 5203635816410220194462 < (-164433873173860097231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2209790054651098394915 rfl
  have hInt4 : (-164433873173860097231 : Int) * 1099511627776 ≤ (-34744352205 : Int) * 5203635816410220194462 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2993845761759121799546 rfl
  have hBridge5 : (rup q11EdgeS004G013082P03AtanRatio) = N3.frac (-34744352205) 1099511627776 := root129_rup_cert (-34744352205 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P03AtanUp = N3.frac (-34744352205) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-34744352205 : Int) * 1099511627776 = (-34744352205 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082P03AtanRatio) = q11EdgeS004G013082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082P03AtanH0 : Rat := ((8734882269229640794245894651649122349998119998724498039759226215482574363580297347256798147305562922754421077110353728437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G013082P03AtanH1 : Rat := ((9631203088891371788930932385373938189186890159865336973783552077466292774524576864271472924301947 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G013082P03AtanH2 : Rat := ((19118005852037942764243480172579190186186918117538020154582168997045271637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G013082P03AtanH3 : Rat := ((9036023857535294576225290933695387021138620833375 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G013082P03AtanH4 : Rat := ((3321829871417247432042503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G013082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P03AtanP1 : Rat := ((301792502553644266609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G013082P03AtanP2 : Rat := ((91078714597591381182292305385017472358881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G013082P03AtanP3 : Rat := ((27486873207776234247713615730022083049254398771045600492904529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G013082P03AtanP4 : Rat := ((8295332252749505348249424356485114574597996552798518960708863443031694866459572161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G013082P03AtanP5 : Rat := ((2503469080071232739662058808922458343077218055535084961521613768591909246732603520201016843424758272049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G013082P03AtanP6 : Rat := ((755528198740366969541272910044599003116950531081847941932876692891140148142591974853830321592163734200820853999674708711841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G013082P03AtanH6_exact : hsum (-q11EdgeS004G013082P03AtanDown ^ 2) 6 0 = q11EdgeS004G013082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge8 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (-301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082P03AtanH5_exact : hsum (-q11EdgeS004G013082P03AtanDown ^ 2) 5 1 = q11EdgeS004G013082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge8 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (-301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-301792502553644266609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH6)) = q11EdgeS004G013082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P03AtanDown ^ 2) 5 0 q11EdgeS004G013082P03AtanH6 q11EdgeS004G013082P03AtanH5 q11EdgeS004G013082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b69d128d348dfd05 : q11EdgeS004G013082P03AtanH4 = N3.frac (3321829871417247432042503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanH4_exact : hsum (-q11EdgeS004G013082P03AtanDown ^ 2) 4 2 = q11EdgeS004G013082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge8 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (-301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P03AtanH4 = N3.frac (3321829871417247432042503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b69d128d348dfd05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-301792502553644266609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-301792502553644266609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH5) = N3.frac (-301792502553644266609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-301792502553644266609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321829871417247432042503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH5)) = N3.frac (3321829871417247432042503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321829871417247432042503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321829871417247432042503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH5)) = q11EdgeS004G013082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P03AtanDown ^ 2) 4 1 q11EdgeS004G013082P03AtanH5 q11EdgeS004G013082P03AtanH4 q11EdgeS004G013082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_01077412f58d9d15 : q11EdgeS004G013082P03AtanH3 = N3.frac (9036023857535294576225290933695387021138620833375) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanH3_exact : hsum (-q11EdgeS004G013082P03AtanDown ^ 2) 3 3 = q11EdgeS004G013082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge8 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (-301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P03AtanH3 = N3.frac (9036023857535294576225290933695387021138620833375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_01077412f58d9d15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P03AtanH4 = N3.frac (3321829871417247432042503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b69d128d348dfd05
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-301792502553644266609 : Int) * (3321829871417247432042503 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1002503349952461451429852676659166140351682327 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH4) = N3.frac (-1002503349952461451429852676659166140351682327) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1002503349952461451429852676659166140351682327 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036023857535294576225290933695387021138620833375 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH4)) = N3.frac (9036023857535294576225290933695387021138620833375) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036023857535294576225290933695387021138620833375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036023857535294576225290933695387021138620833375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH4)) = q11EdgeS004G013082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P03AtanDown ^ 2) 3 2 q11EdgeS004G013082P03AtanH4 q11EdgeS004G013082P03AtanH3 q11EdgeS004G013082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9051b628be7ab2c2 : q11EdgeS004G013082P03AtanH2 = N3.frac (19118005852037942764243480172579190186186918117538020154582168997045271637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanH2_exact : hsum (-q11EdgeS004G013082P03AtanDown ^ 2) 2 4 = q11EdgeS004G013082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge8 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (-301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P03AtanH2 = N3.frac (19118005852037942764243480172579190186186918117538020154582168997045271637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9051b628be7ab2c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P03AtanH3 = N3.frac (9036023857535294576225290933695387021138620833375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_01077412f58d9d15
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-301792502553644266609 : Int) * (9036023857535294576225290933695387021138620833375 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2727004253100010905132615530544873601511190663658275265669630265275375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH3) = N3.frac (-2727004253100010905132615530544873601511190663658275265669630265275375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2727004253100010905132615530544873601511190663658275265669630265275375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19118005852037942764243480172579190186186918117538020154582168997045271637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH3)) = N3.frac (19118005852037942764243480172579190186186918117538020154582168997045271637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19118005852037942764243480172579190186186918117538020154582168997045271637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19118005852037942764243480172579190186186918117538020154582168997045271637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH3)) = q11EdgeS004G013082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P03AtanDown ^ 2) 2 3 q11EdgeS004G013082P03AtanH3 q11EdgeS004G013082P03AtanH2 q11EdgeS004G013082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bc21a204b25e9212 : q11EdgeS004G013082P03AtanH1 = N3.frac (9631203088891371788930932385373938189186890159865336973783552077466292774524576864271472924301947) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanH1_exact : hsum (-q11EdgeS004G013082P03AtanDown ^ 2) 1 5 = q11EdgeS004G013082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge8 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (-301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P03AtanH1 = N3.frac (9631203088891371788930932385373938189186890159865336973783552077466292774524576864271472924301947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bc21a204b25e9212
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P03AtanH2 = N3.frac (19118005852037942764243480172579190186186918117538020154582168997045271637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9051b628be7ab2c2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-301792502553644266609 : Int) * (19118005852037942764243480172579190186186918117538020154582168997045271637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5769670829921746874731953008220765368280634360967515625952051575362628899797492277438053868933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH2) = N3.frac (-5769670829921746874731953008220765368280634360967515625952051575362628899797492277438053868933) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5769670829921746874731953008220765368280634360967515625952051575362628899797492277438053868933 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631203088891371788930932385373938189186890159865336973783552077466292774524576864271472924301947 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH2)) = N3.frac (9631203088891371788930932385373938189186890159865336973783552077466292774524576864271472924301947) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631203088891371788930932385373938189186890159865336973783552077466292774524576864271472924301947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631203088891371788930932385373938189186890159865336973783552077466292774524576864271472924301947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH2)) = q11EdgeS004G013082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P03AtanDown ^ 2) 1 4 q11EdgeS004G013082P03AtanH2 q11EdgeS004G013082P03AtanH1 q11EdgeS004G013082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c22aa12fe4202056 : q11EdgeS004G013082P03AtanH0 = N3.frac (8734882269229640794245894651649122349998119998724498039759226215482574363580297347256798147305562922754421077110353728437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanH0_exact : hsum (-q11EdgeS004G013082P03AtanDown ^ 2) 0 6 = q11EdgeS004G013082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge8 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (-301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P03AtanH0 = N3.frac (8734882269229640794245894651649122349998119998724498039759226215482574363580297347256798147305562922754421077110353728437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c22aa12fe4202056
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P03AtanH1 = N3.frac (9631203088891371788930932385373938189186890159865336973783552077466292774524576864271472924301947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bc21a204b25e9212
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-301792502553644266609 : Int) * (9631203088891371788930932385373938189186890159865336973783552077466292774524576864271472924301947 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2906624882798915869105280958725447416362981893919413324987329842956896466924077930429537377715969750856746020085787723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH1) = N3.frac (-2906624882798915869105280958725447416362981893919413324987329842956896466924077930429537377715969750856746020085787723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2906624882798915869105280958725447416362981893919413324987329842956896466924077930429537377715969750856746020085787723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734882269229640794245894651649122349998119998724498039759226215482574363580297347256798147305562922754421077110353728437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH1)) = N3.frac (8734882269229640794245894651649122349998119998724498039759226215482574363580297347256798147305562922754421077110353728437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734882269229640794245894651649122349998119998724498039759226215482574363580297347256798147305562922754421077110353728437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734882269229640794245894651649122349998119998724498039759226215482574363580297347256798147305562922754421077110353728437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P03AtanDown ^ 2)) * q11EdgeS004G013082P03AtanH1)) = q11EdgeS004G013082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P03AtanDown ^ 2) 0 5 q11EdgeS004G013082P03AtanH1 q11EdgeS004G013082P03AtanH0 q11EdgeS004G013082P03AtanH1_exact hBridge33
theorem q11EdgeS004G013082P03AtanP0_exact : (q11EdgeS004G013082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G013082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dd59c84d7544076c : q11EdgeS004G013082P03AtanP1 = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanP1_exact : (q11EdgeS004G013082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G013082P03AtanP1 = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dd59c84d7544076c
  have hBridge2 : q11EdgeS004G013082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge10 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (301792502553644266609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P03AtanP0 * (q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301792502553644266609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (301792502553644266609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P03AtanP0 * (q11EdgeS004G013082P03AtanDown ^ 2)) = q11EdgeS004G013082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P03AtanDown ^ 2) 0 q11EdgeS004G013082P03AtanP0 q11EdgeS004G013082P03AtanP1 q11EdgeS004G013082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_12a476ec483c5e2a : q11EdgeS004G013082P03AtanP2 = N3.frac (91078714597591381182292305385017472358881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanP2_exact : (q11EdgeS004G013082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G013082P03AtanP2 = N3.frac (91078714597591381182292305385017472358881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_12a476ec483c5e2a
  have hBridge2 : q11EdgeS004G013082P03AtanP1 = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dd59c84d7544076c
  have hBridge3 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge10 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301792502553644266609 : Int) * (301792502553644266609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (91078714597591381182292305385017472358881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P03AtanP1 * (q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (91078714597591381182292305385017472358881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91078714597591381182292305385017472358881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (91078714597591381182292305385017472358881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P03AtanP1 * (q11EdgeS004G013082P03AtanDown ^ 2)) = q11EdgeS004G013082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P03AtanDown ^ 2) 1 q11EdgeS004G013082P03AtanP1 q11EdgeS004G013082P03AtanP2 q11EdgeS004G013082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e8d661fe331c220a : q11EdgeS004G013082P03AtanP3 = N3.frac (27486873207776234247713615730022083049254398771045600492904529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanP3_exact : (q11EdgeS004G013082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G013082P03AtanP3 = N3.frac (27486873207776234247713615730022083049254398771045600492904529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e8d661fe331c220a
  have hBridge2 : q11EdgeS004G013082P03AtanP2 = N3.frac (91078714597591381182292305385017472358881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_12a476ec483c5e2a
  have hBridge3 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge10 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91078714597591381182292305385017472358881 : Int) * (301792502553644266609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (27486873207776234247713615730022083049254398771045600492904529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P03AtanP2 * (q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (27486873207776234247713615730022083049254398771045600492904529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27486873207776234247713615730022083049254398771045600492904529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (27486873207776234247713615730022083049254398771045600492904529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P03AtanP2 * (q11EdgeS004G013082P03AtanDown ^ 2)) = q11EdgeS004G013082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P03AtanDown ^ 2) 2 q11EdgeS004G013082P03AtanP2 q11EdgeS004G013082P03AtanP3 q11EdgeS004G013082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a753868f35b03491 : q11EdgeS004G013082P03AtanP4 = N3.frac (8295332252749505348249424356485114574597996552798518960708863443031694866459572161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanP4_exact : (q11EdgeS004G013082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G013082P03AtanP4 = N3.frac (8295332252749505348249424356485114574597996552798518960708863443031694866459572161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a753868f35b03491
  have hBridge2 : q11EdgeS004G013082P03AtanP3 = N3.frac (27486873207776234247713615730022083049254398771045600492904529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e8d661fe331c220a
  have hBridge3 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge10 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27486873207776234247713615730022083049254398771045600492904529 : Int) * (301792502553644266609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (8295332252749505348249424356485114574597996552798518960708863443031694866459572161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P03AtanP3 * (q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (8295332252749505348249424356485114574597996552798518960708863443031694866459572161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8295332252749505348249424356485114574597996552798518960708863443031694866459572161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (8295332252749505348249424356485114574597996552798518960708863443031694866459572161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P03AtanP3 * (q11EdgeS004G013082P03AtanDown ^ 2)) = q11EdgeS004G013082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P03AtanDown ^ 2) 3 q11EdgeS004G013082P03AtanP3 q11EdgeS004G013082P03AtanP4 q11EdgeS004G013082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_110bbe0b5caae663 : q11EdgeS004G013082P03AtanP5 = N3.frac (2503469080071232739662058808922458343077218055535084961521613768591909246732603520201016843424758272049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanP5_exact : (q11EdgeS004G013082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G013082P03AtanP5 = N3.frac (2503469080071232739662058808922458343077218055535084961521613768591909246732603520201016843424758272049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_110bbe0b5caae663
  have hBridge2 : q11EdgeS004G013082P03AtanP4 = N3.frac (8295332252749505348249424356485114574597996552798518960708863443031694866459572161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a753868f35b03491
  have hBridge3 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge10 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8295332252749505348249424356485114574597996552798518960708863443031694866459572161 : Int) * (301792502553644266609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2503469080071232739662058808922458343077218055535084961521613768591909246732603520201016843424758272049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P03AtanP4 * (q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (2503469080071232739662058808922458343077218055535084961521613768591909246732603520201016843424758272049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2503469080071232739662058808922458343077218055535084961521613768591909246732603520201016843424758272049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2503469080071232739662058808922458343077218055535084961521613768591909246732603520201016843424758272049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P03AtanP4 * (q11EdgeS004G013082P03AtanDown ^ 2)) = q11EdgeS004G013082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P03AtanDown ^ 2) 4 q11EdgeS004G013082P03AtanP4 q11EdgeS004G013082P03AtanP5 q11EdgeS004G013082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_36f3d6cdc6ac93ab : q11EdgeS004G013082P03AtanP6 = N3.frac (755528198740366969541272910044599003116950531081847941932876692891140148142591974853830321592163734200820853999674708711841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanP6_exact : (q11EdgeS004G013082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G013082P03AtanP6 = N3.frac (755528198740366969541272910044599003116950531081847941932876692891140148142591974853830321592163734200820853999674708711841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_36f3d6cdc6ac93ab
  have hBridge2 : q11EdgeS004G013082P03AtanP5 = N3.frac (2503469080071232739662058808922458343077218055535084961521613768591909246732603520201016843424758272049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_110bbe0b5caae663
  have hBridge3 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17372176103 : Int) * (-17372176103 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (301792502553644266609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P03AtanDown ^ 2) = (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanDown) := pow_two q11EdgeS004G013082P03AtanDown
  have hBridge10 : (q11EdgeS004G013082P03AtanDown ^ 2) = N3.frac (301792502553644266609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2503469080071232739662058808922458343077218055535084961521613768591909246732603520201016843424758272049 : Int) * (301792502553644266609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (755528198740366969541272910044599003116950531081847941932876692891140148142591974853830321592163734200820853999674708711841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P03AtanP5 * (q11EdgeS004G013082P03AtanDown ^ 2)) = N3.frac (755528198740366969541272910044599003116950531081847941932876692891140148142591974853830321592163734200820853999674708711841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (755528198740366969541272910044599003116950531081847941932876692891140148142591974853830321592163734200820853999674708711841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (755528198740366969541272910044599003116950531081847941932876692891140148142591974853830321592163734200820853999674708711841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P03AtanP5 * (q11EdgeS004G013082P03AtanDown ^ 2)) = q11EdgeS004G013082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P03AtanDown ^ 2) 5 q11EdgeS004G013082P03AtanP5 q11EdgeS004G013082P03AtanP6 q11EdgeS004G013082P03AtanP5_exact hBridge19
def q11EdgeS004G013082P03AtanSeries : QI := ⟨((-596203186862628335439686650882147323122525361807857584051508250397639954194183496128530829871167916326004584588578435557864184722743353154475712214710431487 : Rat) / (45045 * 2 ^ 507)), ((-596203186845462910123023191445399032177221506241433776827459981451705532148805438622120364735813656157440395488287526642413720432857447330031734115838382337 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G013082P03AtanShifted : QI := ⟨((777672691416986497995700234952383192664858634942611773575319860066175459016916244600467722247030276977426068591054335772521930422653338897726624453529024252923465809975089 : Rat) / (4295825958251953125 * 2 ^ 507)), ((155534538283724704104593863291214621280884154970715433811132028024231484688324144754919526152846005890826094159262730139516149861267141370004501575809680074008673102242243 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G013082P03AtanPositive : QI := ⟨((409928669198221021724824316100030458233994575838169491918550157685549207552513297935720267492170775151329101787950480173233586844292724240520492857261973835744376695905853 : Rat) / (859165191650390625 * 2 ^ 507)), ((2049643345992742131160390288464577172593540398123638978352607587096253994218659815268496037656462354144282339203411395525043994968337269879911176771955551907785581003352271 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G013082P03AtanValue : QI := ⟨((626027841695 : Rat) / 549755813888), ((19563370053 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_0610a673690dad58 : q11EdgeS004G013082P03AtanSeries.lo = N3.frac (-596203186862628335439686650882147323122525361807857584051508250397639954194183496128530829871167916326004584588578435557864184722743353154475712214710431487) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_280f2f299dd74443 : q11EdgeS004G013082P03AtanSeries.hi = N3.frac (-596203186845462910123023191445399032177221506241433776827459981451705532148805438622120364735813656157440395488287526642413720432857447330031734115838382337) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanSeries_exact : atser q11EdgeS004G013082P03AtanRatio = q11EdgeS004G013082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082P03AtanRatio q11EdgeS004G013082P03AtanDown q11EdgeS004G013082P03AtanUp q11EdgeS004G013082P03AtanH0 q11EdgeS004G013082P03AtanP6 q11EdgeS004G013082P03AtanSeries
    q11EdgeS004G013082P03AtanDown_exact q11EdgeS004G013082P03AtanUp_exact q11EdgeS004G013082P03AtanH0_exact q11EdgeS004G013082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P03AtanDown = N3.frac (-17372176103) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G013082P03AtanUp = N3.frac (-34744352205) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082P03AtanH0 = N3.frac (8734882269229640794245894651649122349998119998724498039759226215482574363580297347256798147305562922754421077110353728437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c22aa12fe4202056
  have hBridge7 : q11EdgeS004G013082P03AtanP6 = N3.frac (755528198740366969541272910044599003116950531081847941932876692891140148142591974853830321592163734200820853999674708711841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_36f3d6cdc6ac93ab
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17372176103 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17372176102 rfl
  have hBridge11 : q11EdgeS004G013082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-17372176103 : Int) * (8734882269229640794245894651649122349998119998724498039759226215482574363580297347256798147305562922754421077110353728437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-151743913020029578025072470973234392829560542336768115326975573534377506971910075097648841378916374045637188773376007335030202941011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanH0) = N3.frac (-151743913020029578025072470973234392829560542336768115326975573534377506971910075097648841378916374045637188773376007335030202941011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G013082P03AtanDown) = N3.frac (17372176103) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17372176103) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17372176103 : Int) * (755528198740366969541272910044599003116950531081847941932876692891140148142591974853830321592163734200820853999674708711841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13125168919300037769715430120078051466165910530293237553926052114289134861986616142035288030780191735346743842837200944457330133335623 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G013082P03AtanDown) * q11EdgeS004G013082P03AtanP6) = N3.frac (13125168919300037769715430120078051466165910530293237553926052114289134861986616142035288030780191735346743842837200944457330133335623) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13125168919300037769715430120078051466165910530293237553926052114289134861986616142035288030780191735346743842837200944457330133335623 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13125168919300037769715430120078051466165910530293237553926052114289134861986616142035288030780191735346743842837200944457330133335623 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G013082P03AtanDown) * q11EdgeS004G013082P03AtanP6) / (13 : Rat)) = N3.frac (13125168919300037769715430120078051466165910530293237553926052114289134861986616142035288030780191735346743842837200944457330133335623) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-151743913020029578025072470973234392829560542336768115326975573534377506971910075097648841378916374045637188773376007335030202941011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13125168919300037769715430120078051466165910530293237553926052114289134861986616142035288030780191735346743842837200944457330133335623 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-596203186862628335439686650882147323122525361807857584051508250397639954194183496128530829871167916326004584588578435557864184722743353154475712214710431487 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanH0) - (((-q11EdgeS004G013082P03AtanDown) * q11EdgeS004G013082P03AtanP6) / (13 : Rat))) = N3.frac (-596203186862628335439686650882147323122525361807857584051508250397639954194183496128530829871167916326004584588578435557864184722743353154475712214710431487) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-151743913020029578025072470973234392829560542336768115326975573534377506971910075097648841378916374045637188773376007335030202941011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13125168919300037769715430120078051466165910530293237553926052114289134861986616142035288030780191735346743842837200944457330133335623 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-596203186862628335348729230271398061378397431075716687390978490422707817945475954976507125277600666461700038535271706831911249891881550609386414390694564097 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanH0) + (((-q11EdgeS004G013082P03AtanDown) * q11EdgeS004G013082P03AtanP6) / (13 : Rat))) = N3.frac (-596203186862628335348729230271398061378397431075716687390978490422707817945475954976507125277600666461700038535271706831911249891881550609386414390694564097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-34744352205 : Int) * 549755813888 - (-17372176103 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G013082P03AtanUp - q11EdgeS004G013082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-596203186862628335348729230271398061378397431075716687390978490422707817945475954976507125277600666461700038535271706831911249891881550609386414390694564097 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-596203186845462910123023191445399032177221506241433776827459981451705532148805438622120364735813656157440395488287526642413720432857447330031734115838382337 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanH0) + (((-q11EdgeS004G013082P03AtanDown) * q11EdgeS004G013082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P03AtanUp - q11EdgeS004G013082P03AtanDown)) = N3.frac (-596203186845462910123023191445399032177221506241433776827459981451705532148805438622120364735813656157440395488287526642413720432857447330031734115838382337) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G013082P03AtanSeries.lo = N3.frac (-596203186862628335439686650882147323122525361807857584051508250397639954194183496128530829871167916326004584588578435557864184722743353154475712214710431487) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0610a673690dad58
  have hBridge53 : q11EdgeS004G013082P03AtanSeries.hi = N3.frac (-596203186845462910123023191445399032177221506241433776827459981451705532148805438622120364735813656157440395488287526642413720432857447330031734115838382337) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_280f2f299dd74443
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-596203186862628335439686650882147323122525361807857584051508250397639954194183496128530829871167916326004584588578435557864184722743353154475712214710431487 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-596203186862628335439686650882147323122525361807857584051508250397639954194183496128530829871167916326004584588578435557864184722743353154475712214710431487 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanH0) - (((-q11EdgeS004G013082P03AtanDown) * q11EdgeS004G013082P03AtanP6) / (13 : Rat))) = q11EdgeS004G013082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-596203186845462910123023191445399032177221506241433776827459981451705532148805438622120364735813656157440395488287526642413720432857447330031734115838382337 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-596203186845462910123023191445399032177221506241433776827459981451705532148805438622120364735813656157440395488287526642413720432857447330031734115838382337 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G013082P03AtanDown * q11EdgeS004G013082P03AtanH0) + (((-q11EdgeS004G013082P03AtanDown) * q11EdgeS004G013082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P03AtanUp - q11EdgeS004G013082P03AtanDown)) = q11EdgeS004G013082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6944d7139377692e : q11EdgeS004G013082P03AtanShifted.lo = N3.frac (777672691416986497995700234952383192664858634942611773575319860066175459016916244600467722247030276977426068591054335772521930422653338897726624453529024252923465809975089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16bd4a8f9255f0e2 : q11EdgeS004G013082P03AtanShifted.hi = N3.frac (155534538283724704104593863291214621280884154970715433811132028024231484688324144754919526152846005890826094159262730139516149861267141370004501575809680074008673102242243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanShifted_exact : atanS q11EdgeS004G013082P03AtanReduced = q11EdgeS004G013082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082P03AtanReduced q11EdgeS004G013082P03AtanRatio q11EdgeS004G013082P03AtanIndex q11EdgeS004G013082P03AtanSeries q11EdgeS004G013082P03AtanShifted
    q11EdgeS004G013082P03AtanIndex_exact q11EdgeS004G013082P03AtanRatio_exact q11EdgeS004G013082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082P03AtanSeries.lo = N3.frac (-596203186862628335439686650882147323122525361807857584051508250397639954194183496128530829871167916326004584588578435557864184722743353154475712214710431487) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0610a673690dad58
  have hBridge9 : q11EdgeS004G013082P03AtanSeries.hi = N3.frac (-596203186845462910123023191445399032177221506241433776827459981451705532148805438622120364735813656157440395488287526642413720432857447330031734115838382337) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_280f2f299dd74443
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-596203186862628335439686650882147323122525361807857584051508250397639954194183496128530829871167916326004584588578435557864184722743353154475712214710431487 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (777672691416986497995700234952383192664858634942611773575319860066175459016916244600467722247030276977426068591054335772521930422653338897726624453529024252923465809975089 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G013082P03AtanSeries.lo) = N3.frac (777672691416986497995700234952383192664858634942611773575319860066175459016916244600467722247030276977426068591054335772521930422653338897726624453529024252923465809975089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-596203186845462910123023191445399032177221506241433776827459981451705532148805438622120364735813656157440395488287526642413720432857447330031734115838382337 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (155534538283724704104593863291214621280884154970715433811132028024231484688324144754919526152846005890826094159262730139516149861267141370004501575809680074008673102242243 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G013082P03AtanSeries.hi) = N3.frac (155534538283724704104593863291214621280884154970715433811132028024231484688324144754919526152846005890826094159262730139516149861267141370004501575809680074008673102242243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082P03AtanShifted.lo = N3.frac (777672691416986497995700234952383192664858634942611773575319860066175459016916244600467722247030276977426068591054335772521930422653338897726624453529024252923465809975089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6944d7139377692e
  have hBridge21 : q11EdgeS004G013082P03AtanShifted.hi = N3.frac (155534538283724704104593863291214621280884154970715433811132028024231484688324144754919526152846005890826094159262730139516149861267141370004501575809680074008673102242243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16bd4a8f9255f0e2
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (777672691416986497995700234952383192664858634942611773575319860066175459016916244600467722247030276977426068591054335772521930422653338897726624453529024252923465809975089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (777672691416986497995700234952383192664858634942611773575319860066175459016916244600467722247030276977426068591054335772521930422653338897726624453529024252923465809975089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G013082P03AtanSeries.lo) = q11EdgeS004G013082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (155534538283724704104593863291214621280884154970715433811132028024231484688324144754919526152846005890826094159262730139516149861267141370004501575809680074008673102242243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (155534538283724704104593863291214621280884154970715433811132028024231484688324144754919526152846005890826094159262730139516149861267141370004501575809680074008673102242243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G013082P03AtanSeries.hi) = q11EdgeS004G013082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_10543c9375b6a50c : q11EdgeS004G013082P03AtanPositive.lo = N3.frac (409928669198221021724824316100030458233994575838169491918550157685549207552513297935720267492170775151329101787950480173233586844292724240520492857261973835744376695905853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2df667bedfded228 : q11EdgeS004G013082P03AtanPositive.hi = N3.frac (2049643345992742131160390288464577172593540398123638978352607587096253994218659815268496037656462354144282339203411395525043994968337269879911176771955551907785581003352271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P03AtanPositive_exact : atanP q11EdgeS004G013082P03AtanMagnitude = q11EdgeS004G013082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082P03AtanMagnitude q11EdgeS004G013082P03AtanReduced q11EdgeS004G013082P03AtanShifted q11EdgeS004G013082P03AtanPositive
    q11EdgeS004G013082P03AtanReduced_exact q11EdgeS004G013082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P03AtanMagnitude = N3.frac (2114341101198860097231) (974953614012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (974953614012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 974953614012499999999 rfl
  have hInt7 : (1 : Int) * 974953614012500000000 < (2114341101198860097231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139387487186360097230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082P03AtanShifted.lo = N3.frac (777672691416986497995700234952383192664858634942611773575319860066175459016916244600467722247030276977426068591054335772521930422653338897726624453529024252923465809975089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6944d7139377692e
  have hBridge24 : q11EdgeS004G013082P03AtanShifted.hi = N3.frac (155534538283724704104593863291214621280884154970715433811132028024231484688324144754919526152846005890826094159262730139516149861267141370004501575809680074008673102242243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16bd4a8f9255f0e2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (155534538283724704104593863291214621280884154970715433811132028024231484688324144754919526152846005890826094159262730139516149861267141370004501575809680074008673102242243 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (409928669198221021724824316100030458233994575838169491918550157685549207552513297935720267492170775151329101787950480173233586844292724240520492857261973835744376695905853 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P03AtanShifted.hi) = N3.frac (409928669198221021724824316100030458233994575838169491918550157685549207552513297935720267492170775151329101787950480173233586844292724240520492857261973835744376695905853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (777672691416986497995700234952383192664858634942611773575319860066175459016916244600467722247030276977426068591054335772521930422653338897726624453529024252923465809975089 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2049643345992742131160390288464577172593540398123638978352607587096253994218659815268496037656462354144282339203411395525043994968337269879911176771955551907785581003352271 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P03AtanShifted.lo) = N3.frac (2049643345992742131160390288464577172593540398123638978352607587096253994218659815268496037656462354144282339203411395525043994968337269879911176771955551907785581003352271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082P03AtanPositive.lo = N3.frac (409928669198221021724824316100030458233994575838169491918550157685549207552513297935720267492170775151329101787950480173233586844292724240520492857261973835744376695905853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10543c9375b6a50c
  have hBridge46 : q11EdgeS004G013082P03AtanPositive.hi = N3.frac (2049643345992742131160390288464577172593540398123638978352607587096253994218659815268496037656462354144282339203411395525043994968337269879911176771955551907785581003352271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2df667bedfded228
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (409928669198221021724824316100030458233994575838169491918550157685549207552513297935720267492170775151329101787950480173233586844292724240520492857261973835744376695905853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (409928669198221021724824316100030458233994575838169491918550157685549207552513297935720267492170775151329101787950480173233586844292724240520492857261973835744376695905853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P03AtanShifted.hi) = q11EdgeS004G013082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2049643345992742131160390288464577172593540398123638978352607587096253994218659815268496037656462354144282339203411395525043994968337269879911176771955551907785581003352271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2049643345992742131160390288464577172593540398123638978352607587096253994218659815268496037656462354144282339203411395525043994968337269879911176771955551907785581003352271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P03AtanShifted.lo) = q11EdgeS004G013082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082P03AtanValue_exact : atanI q11EdgeS004G013082P03AtanArgument = q11EdgeS004G013082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082P03AtanArgument q11EdgeS004G013082P03AtanMagnitude q11EdgeS004G013082P03AtanPositive q11EdgeS004G013082P03AtanValue
    q11EdgeS004G013082P03AtanMagnitude_exact q11EdgeS004G013082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P03AtanArgument = N3.frac (2114341101198860097231) (974953614012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (974953614012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 974953614012499999999 rfl
  have hInt7 : (0 : Int) * 974953614012500000000 ≤ (2114341101198860097231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2114341101198860097231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P03AtanPositive.lo = N3.frac (409928669198221021724824316100030458233994575838169491918550157685549207552513297935720267492170775151329101787950480173233586844292724240520492857261973835744376695905853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10543c9375b6a50c
  have hBridge10 : q11EdgeS004G013082P03AtanPositive.hi = N3.frac (2049643345992742131160390288464577172593540398123638978352607587096253994218659815268496037656462354144282339203411395525043994968337269879911176771955551907785581003352271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2df667bedfded228
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1252055683390 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (409928669198221021724824316100030458233994575838169491918550157685549207552513297935720267492170775151329101787950480173233586844292724240520492857261973835744376695905853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175549789406626798431392836460850320502767596017703890174153372169872087121792534445952767146351261434389460341981320895583295769487677733493432689094073553964986875772928 rfl
  have hInt13 : (409928669198221021724824316100030458233994575838169491918550157685549207552513297935720267492170775151329101787950480173233586844292724240520492857261973835744376695905853 : Int) * 1099511627776 < ((1252055683390 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 184435269022771908928822324412194610677893148523335791081400484460719580014556501991344355189635927918300214185669908104929866635564586744258480214381126446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G013082P03AtanPositive.lo) = N3.frac (1252055683390) 1099511627776 := root129_rdn_cert (1252055683390 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1252055683392 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2049643345992742131160390288464577172593540398123638978352607587096253994218659815268496037656462354144282339203411395525043994968337269879911176771955551907785581003352271 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 877748968444943546653065251641533817445835392680710593264490209942902793041494718552261902828907517533219404236157857909054427010228886237767250747770416577758799956279295 rfl
  have hInt17 : (2049643345992742131160390288464577172593540398123638978352607587096253994218659815268496037656462354144282339203411395525043994968337269879911176771955551907785581003352271 : Int) * 1099511627776 ≤ (1252055683392 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 922176323702049990148010552723690838457468330024487813013279073210055542640250463634223708851028429230228968402098287093511385015032436150992313769605583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G013082P03AtanPositive.hi) = N3.frac (1252055683392) 1099511627776 := root129_rup_cert (1252055683392 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082P03AtanValue.lo = N3.frac (626027841695) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G013082P03AtanValue.hi = N3.frac (19563370053) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1252055683390 : Int) * 549755813888 = (626027841695 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082P03AtanPositive.lo) = q11EdgeS004G013082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1252055683392 : Int) * 17179869184 = (19563370053 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082P03AtanPositive.hi) = q11EdgeS004G013082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082P03 : EV := ⟨⟨((7775657203 : Rat) / 137438953472), ((31102629147 : Rat) / 549755813888)⟩, ⟨((281606203275 : Rat) / 549755813888), ((281606203495 : Rat) / 549755813888)⟩, ⟨((626027841695 : Rat) / 549755813888), ((19563370053 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS004G013082P03AtU_exact : edge q11EdgeS004G013082P03U q11EdgeS004G013082Y = q11EdgeS004G013082P03 := by
  refine q11Edge082_exact q11EdgeS004G013082P03U q11EdgeS004G013082Y q11EdgeS004G013082P03LogArgument q11EdgeS004G013082P03AtanArgument q11EdgeS004G013082P03LogValue q11EdgeS004G013082P03AtanValue q11EdgeS004G013082P03
    q11EdgeS004G013082P03LogArgument_exact q11EdgeS004G013082P03AtanArgument_exact q11EdgeS004G013082P03LogValue_exact q11EdgeS004G013082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P03U = N3.frac (2114341101198860097231) (1395006319402915251250) := rfl
  have hBridge5 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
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
  have hInt17 : 0 < (1395006319402915251250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1395006319402915251249 rfl
  have hInt18 : (0 : Int) * 1395006319402915251250 ≤ (2114341101198860097231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2114341101198860097231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082P03LogValue.lo = N3.frac (281606203275) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G013082P03LogValue.hi = N3.frac (281606203495) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (281606203275 : Int) * (549755813888 : Int) = (281606203275 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.lo) = N3.frac (281606203275) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (281606203495 : Int) * (549755813888 : Int) = (281606203495 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.hi) = N3.frac (281606203495) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082P03AtanValue.lo = N3.frac (626027841695) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G013082P03AtanValue.hi = N3.frac (19563370053) (17179869184) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((281606203275 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-268149610613 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.lo) - (1 : Rat)) = N3.frac (-268149610613) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1395006319402915251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (766912834502252960150831759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2114341101198860097231 : Int) * (-268149610613 : Int) * (766912834502252960150831759360000 : Int) = (-566959742989535962551955969512603 : Int) * 1395006319402915251250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.lo) - (1 : Rat))) = N3.frac (-566959742989535962551955969512603) (766912834502252960150831759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4793205215639081000942698496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (626027841695 : Int) * (4793205215639081000942698496 : Int) = (3814675667081159273444921875 : Int) * 1116005055522332201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082P03AtanValue.lo) = N3.frac (3814675667081159273444921875) (4793205215639081000942698496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (766912834502252960150831759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4793205215639081000942698496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (766912834502252960150831759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-566959742989535962551955969512603 : Int) * 4793205215639081000942698496 + (3814675667081159273444921875 : Int) * 766912834502252960150831759360000) * (766912834502252960150831759360000 : Int) = (43388363743449521199231530487397 : Int) * 766912834502252960150831759360000 * 4793205215639081000942698496 := rfl
  have hBridge57 : ((q11EdgeS004G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P03AtanValue.lo)) = N3.frac (43388363743449521199231530487397) (766912834502252960150831759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((281606203495 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-268149610393 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.hi) - (1 : Rat)) = N3.frac (-268149610393) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1395006319402915251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (766912834502252960150831759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2114341101198860097231 : Int) * (-268149610393 : Int) * (766912834502252960150831759360000 : Int) = (-566959742524380920288206748121783 : Int) * 1395006319402915251250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.hi) - (1 : Rat))) = N3.frac (-566959742524380920288206748121783) (766912834502252960150831759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (149787662988721281279459328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (19563370053 : Int) * (149787662988721281279459328 : Int) = (119208614596476647922890625 : Int) * 1116005055522332201 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082P03AtanValue.hi) = N3.frac (119208614596476647922890625) (149787662988721281279459328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (766912834502252960150831759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (149787662988721281279459328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (766912834502252960150831759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-566959742524380920288206748121783 : Int) * 149787662988721281279459328 + (119208614596476647922890625 : Int) * 766912834502252960150831759360000) * (766912834502252960150831759360000 : Int) = (43388364209579517076993251878217 : Int) * 766912834502252960150831759360000 * 149787662988721281279459328 := rfl
  have hBridge77 : ((q11EdgeS004G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P03AtanValue.hi)) = N3.frac (43388364209579517076993251878217) (766912834502252960150831759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (766912834502252960150831759360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (62205257624 : Int) * 766912834502252960150831759360000 ≤ (43388363743449521199231530487397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 732642716455784197631672762499072 rfl
  have hInt80 : (43388363743449521199231530487397 : Int) * 1099511627776 < ((62205257624 : Int)+1) * 766912834502252960150831759360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34270118046468762519158996860927 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P03AtanValue.lo))) = N3.frac (62205257624) 1099511627776 := root129_rdn_cert (62205257624 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (766912834502252960150831759360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((62205258294 : Int)-1) * 766912834502252960150831759360000 < (43388364209579517076993251878217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183306957226514062609522614075391 rfl
  have hInt84 : (43388364209579517076993251878217 : Int) * 1099511627776 ≤ (62205258294 : Int) * 766912834502252960150831759360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583605877275738897541309145284608 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P03AtanValue.hi))) = N3.frac (62205258294) 1099511627776 := root129_rup_cert (62205258294 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082P03.g.lo = N3.frac (7775657203) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (62205257624 : Int) * 137438953472 = (7775657203 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P03AtanValue.lo))) = q11EdgeS004G013082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082P03.g.hi = N3.frac (31102629147) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (62205258294 : Int) * 549755813888 = (31102629147 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P03AtanValue.hi))) = q11EdgeS004G013082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082P03.l.lo = N3.frac (281606203275) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (281606203275 : Int) * 549755813888 = (281606203275 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.lo) = q11EdgeS004G013082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082P03.l.hi = N3.frac (281606203495) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (281606203495 : Int) * 549755813888 = (281606203495 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P03LogValue.hi) = q11EdgeS004G013082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082P03.a.lo = N3.frac (626027841695) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (626027841695 : Int) * 549755813888 = (626027841695 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G013082P03AtanValue.lo = q11EdgeS004G013082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082P03.a.hi = N3.frac (19563370053) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (19563370053 : Int) * 17179869184 = (19563370053 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS004G013082P03AtanValue.hi = q11EdgeS004G013082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082P03_exact : edge (q11EdgeS004G013082X - pinnedEdge 3) q11EdgeS004G013082Y = q11EdgeS004G013082P03 := by
  rw [q11EdgeS004G013082P03U_exact]
  exact q11EdgeS004G013082P03AtU_exact

end Li2Lean.P0.Q11Data
end
