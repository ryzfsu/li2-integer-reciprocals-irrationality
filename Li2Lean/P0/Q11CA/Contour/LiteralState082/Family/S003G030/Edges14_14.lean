/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G030.Coordinates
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
def q11EdgeS003G030082E0U : Rat := ((732731371992277481 : Rat) / 316118710728845000)
def q11EdgeS003G030082E0LogArgument : Rat := ((554408024878641821733159141924705361 : Rat) / 99931039272867182911115034025000000)
def q11EdgeS003G030082E0AtanArgument : Rat := ((732731371992277481 : Rat) / 132335790234375000)
theorem q11EdgeS003G030082E0U_exact : q11EdgeS003G030082X = q11EdgeS003G030082E0U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082E0U = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (732731371992277481 : Int) * 316118710728845000 = (732731371992277481 : Int) * 316118710728845000 := rfl
  have hBridge6 : q11EdgeS003G030082X = q11EdgeS003G030082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G030082E0LogArgument_exact : q11EdgeS003G030082E0U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082E0LogArgument := by
  have hBridge1 : q11EdgeS003G030082E0U = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hInt2 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (732731371992277481 : Int) * (732731371992277481 : Int) * (99931039272867182911115034025000000 : Int) = (536895263501685320115727501299705361 : Int) * 316118710728845000 * 316118710728845000 := rfl
  have hBridge6 : (q11EdgeS003G030082E0U * q11EdgeS003G030082E0U) = N3.frac (536895263501685320115727501299705361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0U ^ 2) = (q11EdgeS003G030082E0U * q11EdgeS003G030082E0U) := pow_two q11EdgeS003G030082E0U
  have hBridge8 : (q11EdgeS003G030082E0U ^ 2) = N3.frac (536895263501685320115727501299705361) (99931039272867182911115034025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt10 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26467158046875 : Int) * (26467158046875 : Int) * (3997241570914687316444601361 : Int) = (700510455078260064697265625 : Int) * 63223742145769 * 63223742145769 := rfl
  have hBridge14 : (q11EdgeS003G030082Y * q11EdgeS003G030082Y) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G030082Y ^ 2) = (q11EdgeS003G030082Y * q11EdgeS003G030082Y) := pow_two q11EdgeS003G030082Y
  have hBridge16 : (q11EdgeS003G030082Y ^ 2) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := hBridge15.trans hBridge14
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((536895263501685320115727501299705361 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 99931039272867182911115034025000000) * (99931039272867182911115034025000000 : Int) = (554408024878641821733159141924705361 : Int) * 99931039272867182911115034025000000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082E0U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (554408024878641821733159141924705361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082E0LogArgument = N3.frac (554408024878641821733159141924705361) (99931039272867182911115034025000000) := rfl
  have hInt23 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (554408024878641821733159141924705361 : Int) * 99931039272867182911115034025000000 = (554408024878641821733159141924705361 : Int) * 99931039272867182911115034025000000 := rfl
  have hBridge26 : ((q11EdgeS003G030082E0U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082E0AtanArgument_exact : q11EdgeS003G030082E0U / q11EdgeS003G030082Y = q11EdgeS003G030082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G030082E0U = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (732731371992277481 : Int) * 63223742145769 * (132335790234375000 : Int) = (732731371992277481 : Int) * 316118710728845000 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082E0U / q11EdgeS003G030082Y) = N3.frac (732731371992277481) (132335790234375000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082E0AtanArgument = N3.frac (732731371992277481) (132335790234375000) := rfl
  have hInt10 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (732731371992277481 : Int) * 132335790234375000 = (732731371992277481 : Int) * 132335790234375000 := rfl
  have hBridge13 : (q11EdgeS003G030082E0U / q11EdgeS003G030082Y) = q11EdgeS003G030082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082E0LogK : Int := 3
def q11EdgeS003G030082E0LogDown : Rat := ((762498411807 : Rat) / 1099511627776)
def q11EdgeS003G030082E0LogUp : Rat := ((23828075369 : Rat) / 34359738368)
def q11EdgeS003G030082E0LogY : Rat := ((-337013215969 : Rat) / 1862010039583)
theorem q11EdgeS003G030082E0LogK_exact : logRed q11EdgeS003G030082E0LogArgument = q11EdgeS003G030082E0LogK := by
  have hBridge1 : q11EdgeS003G030082E0LogArgument = N3.frac (554408024878641821733159141924705361) (99931039272867182911115034025000000) := rfl
  have hInt2 : (99931039272867182911115034025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1704023393164328526379367136928241 : Int) * 554408024878641821733159141924705361 + (-9453761820405123058873040998468501 : Int) * 99931039272867182911115034025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082E0LogArgument.num = (554408024878641821733159141924705361 : Int) ∧ q11EdgeS003G030082E0LogArgument.den = (99931039272867182911115034025000000 : Nat) := N3.canonical hInt2 (1704023393164328526379367136928241) (-9453761820405123058873040998468501) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 118 ≤ 554408024878641821733159141924705361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (554408024878641821733159141924705361 : Nat) < 2 ^ (118 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 554408024878641821733159141924705361 = 118 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 99931039272867182911115034025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99931039272867182911115034025000000 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99931039272867182911115034025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (399724157091468731644460136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (554408024878641821733159141924705361 : Int) * 1 * (399724157091468731644460136100000000 : Int) = (554408024878641821733159141924705361 : Int) * 99931039272867182911115034025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082E0LogArgument / pow2z (2 : Int)) = N3.frac (554408024878641821733159141924705361) (399724157091468731644460136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (399724157091468731644460136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399724157091468731644460136099999999 rfl
  have hInt41 : (4 : Int) * 399724157091468731644460136100000000 < (554408024878641821733159141924705361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64327446270050538621636881374116082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G030082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (118 : Int) - 116 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G030082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 554408024878641821733159141924705361 : Int) - (Nat.log2 99931039272867182911115034025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G030082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G030082E0LogDown_exact : rdn (q11EdgeS003G030082E0LogArgument / pow2z q11EdgeS003G030082E0LogK) = q11EdgeS003G030082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G030082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G030082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E0LogArgument = N3.frac (554408024878641821733159141924705361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799448314182937463288920272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (554408024878641821733159141924705361 : Int) * 1 * (799448314182937463288920272200000000 : Int) = (554408024878641821733159141924705361 : Int) * 99931039272867182911115034025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E0LogArgument / pow2z q11EdgeS003G030082E0LogK) = N3.frac (554408024878641821733159141924705361) (799448314182937463288920272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (799448314182937463288920272200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (762498411807 : Int) * 799448314182937463288920272200000000 ≤ (554408024878641821733159141924705361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119205654092747320142063236903707136 rfl
  have hInt18 : (554408024878641821733159141924705361 : Int) * 1099511627776 < ((762498411807 : Int)+1) * 799448314182937463288920272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 680242660090190143146857035296292863 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082E0LogArgument / pow2z q11EdgeS003G030082E0LogK)) = N3.frac (762498411807) 1099511627776 := root129_rdn_cert (762498411807 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082E0LogDown = N3.frac (762498411807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (762498411807 : Int) * 1099511627776 = (762498411807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082E0LogArgument / pow2z q11EdgeS003G030082E0LogK)) = q11EdgeS003G030082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082E0LogUp_exact : rup (q11EdgeS003G030082E0LogArgument / pow2z q11EdgeS003G030082E0LogK) = q11EdgeS003G030082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G030082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G030082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E0LogArgument = N3.frac (554408024878641821733159141924705361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799448314182937463288920272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (554408024878641821733159141924705361 : Int) * 1 * (799448314182937463288920272200000000 : Int) = (554408024878641821733159141924705361 : Int) * 99931039272867182911115034025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E0LogArgument / pow2z q11EdgeS003G030082E0LogK) = N3.frac (554408024878641821733159141924705361) (799448314182937463288920272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (799448314182937463288920272200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((762498411808 : Int)-1) * 799448314182937463288920272200000000 < (554408024878641821733159141924705361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119205654092747320142063236903707135 rfl
  have hInt18 : (554408024878641821733159141924705361 : Int) * 1099511627776 ≤ (762498411808 : Int) * 799448314182937463288920272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 680242660090190143146857035296292864 rfl
  have hBridge19 : (rup (q11EdgeS003G030082E0LogArgument / pow2z q11EdgeS003G030082E0LogK)) = N3.frac (762498411808) 1099511627776 := root129_rup_cert (762498411808 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082E0LogUp = N3.frac (23828075369) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (762498411808 : Int) * 34359738368 = (23828075369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082E0LogArgument / pow2z q11EdgeS003G030082E0LogK)) = q11EdgeS003G030082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082E0LogY_exact : logCoordinate q11EdgeS003G030082E0LogDown = q11EdgeS003G030082E0LogY := by
  have hBridge1 : q11EdgeS003G030082E0LogDown = N3.frac (762498411807) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((762498411807 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-337013215969 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082E0LogDown - (1 : Rat)) = N3.frac (-337013215969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((762498411807 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1862010039583 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082E0LogDown + (1 : Rat)) = N3.frac (1862010039583) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-337013215969 : Int) * 1099511627776 * (1862010039583 : Int) = (-337013215969 : Int) * 1099511627776 * (1862010039583 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082E0LogDown - (1 : Rat)) / (q11EdgeS003G030082E0LogDown + (1 : Rat))) = N3.frac (-337013215969) (1862010039583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082E0LogDown = ((q11EdgeS003G030082E0LogDown - (1 : Rat)) / (q11EdgeS003G030082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082E0LogDown = N3.frac (-337013215969) (1862010039583) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt23 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-337013215969 : Int) * 1862010039583 = (-337013215969 : Int) * 1862010039583 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082E0LogDown = q11EdgeS003G030082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082E0LogH0 : Rat := ((1755231756785713602464176130335882150585696077438359351179340054267832331948752735344000293993625592177504625567541555486616172 : Rat) / 1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785)
def q11EdgeS003G030082E0LogH1 : Rat := ((170252111775945022488156956302816284961395778021063039030429090688627149004484203879292929409611940067 : Rat) / 500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065)
def q11EdgeS003G030082E0LogH2 : Rat := ((29575366984595403142003093408311569746398178747030806735278573942170945175392 : Rat) / 144409361783012185475922847947477101124717534896352797384686317905898822288585)
def q11EdgeS003G030082E0LogH3 : Rat := ((1221178734149827365256141809322226317697555776365935 : Rat) / 8330312769889296603529286651573629861530678609894453)
def q11EdgeS003G030082E0LogH4 : Rat := ((39160096432226648024433428 : Rat) / 343241057363280637454575011)
def q11EdgeS003G030082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082E0LogP1 : Rat := ((113577907737767836608961 : Rat) / 3467081387507885226813889)
def q11EdgeS003G030082E0LogP2 : Rat := ((12899941126088903012228916383920574727625499521 : Rat) / 12020653347603602602495363133583881474070243304321)
def q11EdgeS003G030082E0LogP3 : Rat := ((1465148323041562357032529894793940976220760078169893853736758369807681 : Rat) / 41676583487160803889155223072864964249557730128817546142766614114256514369)
def q11EdgeS003G030082E0LogP4 : Rat := ((166408481056559835123362062520287828949010636829423646286548851390973867716957661184771229441 : Rat) / 144496106903253697697251930909130161250045121298511967605229572432847886199522086220109932617271041)
def q11EdgeS003G030082E0LogP5 : Rat := ((18900327108224039756057968060420792316249780467089782240778791856580085652294374974970408168421680399485532327620801 : Rat) / 500979762811620543053349887046541895704178727169824760431368552303306520623850203413017021574099471088980394109478376288449)
def q11EdgeS003G030082E0LogP6 : Rat := ((2146659608511502364414004293131517590943913639268474128369105653569071412118730877693051345868345030782632051014300483651457634116926597761 : Rat) / 1736937611162284592591849754487498178916508612528458793889149107537532995329266440969338851328328657048773941517326436705664328863504207753503468161)
theorem q11EdgeS003G030082E0LogH6_exact : hsum (q11EdgeS003G030082E0LogY ^ 2) 6 0 = q11EdgeS003G030082E0LogH6 := by
  have hBridge1 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt2 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge6 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge8 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082E0LogH5_exact : hsum (q11EdgeS003G030082E0LogY ^ 2) 5 1 = q11EdgeS003G030082E0LogH5 := by
  have hBridge1 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt2 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge6 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge8 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113577907737767836608961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3467081387507885226813889 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH6)) = q11EdgeS003G030082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082E0LogY ^ 2) 5 0 q11EdgeS003G030082E0LogH6 q11EdgeS003G030082E0LogH5 q11EdgeS003G030082E0LogH6_exact hBridge32
theorem q11EdgeS003G030082E0LogH4_exact : hsum (q11EdgeS003G030082E0LogY ^ 2) 4 2 = q11EdgeS003G030082E0LogH4 := by
  have hBridge1 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt2 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge6 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge8 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E0LogH4 = N3.frac (39160096432226648024433428) (343241057363280637454575011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38137895262586737494952779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113577907737767836608961 : Int) * (1 : Int) * (38137895262586737494952779 : Int) = (113577907737767836608961 : Int) * 3467081387507885226813889 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH5) = N3.frac (113577907737767836608961) (38137895262586737494952779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38137895262586737494952779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (343241057363280637454575011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38137895262586737494952779 + (113577907737767836608961 : Int) * 9) * (343241057363280637454575011 : Int) = (39160096432226648024433428 : Int) * 9 * 38137895262586737494952779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH5)) = N3.frac (39160096432226648024433428) (343241057363280637454575011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (343241057363280637454575011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (343241057363280637454575011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39160096432226648024433428 : Int) * 343241057363280637454575011 = (39160096432226648024433428 : Int) * 343241057363280637454575011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH5)) = q11EdgeS003G030082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082E0LogY ^ 2) 4 1 q11EdgeS003G030082E0LogH5 q11EdgeS003G030082E0LogH4 q11EdgeS003G030082E0LogH5_exact hBridge32
theorem q11EdgeS003G030082E0LogH3_exact : hsum (q11EdgeS003G030082E0LogY ^ 2) 3 3 = q11EdgeS003G030082E0LogH3 := by
  have hBridge1 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt2 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge6 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge8 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E0LogH3 = N3.frac (1221178734149827365256141809322226317697555776365935) (8330312769889296603529286651573629861530678609894453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082E0LogH4 = N3.frac (39160096432226648024433428) (343241057363280637454575011) := rfl
  have hInt19 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (343241057363280637454575011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1190044681412756657647040950224804265932954087127779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113577907737767836608961 : Int) * (39160096432226648024433428 : Int) * (1190044681412756657647040950224804265932954087127779 : Int) = (4447721819581529658442979871060293109228812748308 : Int) * 3467081387507885226813889 * 343241057363280637454575011 := rfl
  have hBridge23 : ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH4) = N3.frac (4447721819581529658442979871060293109228812748308) (1190044681412756657647040950224804265932954087127779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1190044681412756657647040950224804265932954087127779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8330312769889296603529286651573629861530678609894453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1190044681412756657647040950224804265932954087127779 + (4447721819581529658442979871060293109228812748308 : Int) * 7) * (8330312769889296603529286651573629861530678609894453 : Int) = (1221178734149827365256141809322226317697555776365935 : Int) * 7 * 1190044681412756657647040950224804265932954087127779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH4)) = N3.frac (1221178734149827365256141809322226317697555776365935) (8330312769889296603529286651573629861530678609894453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8330312769889296603529286651573629861530678609894453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8330312769889296603529286651573629861530678609894453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1221178734149827365256141809322226317697555776365935 : Int) * 8330312769889296603529286651573629861530678609894453 = (1221178734149827365256141809322226317697555776365935 : Int) * 8330312769889296603529286651573629861530678609894453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH4)) = q11EdgeS003G030082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082E0LogY ^ 2) 3 2 q11EdgeS003G030082E0LogH4 q11EdgeS003G030082E0LogH3 q11EdgeS003G030082E0LogH4_exact hBridge32
theorem q11EdgeS003G030082E0LogH2_exact : hsum (q11EdgeS003G030082E0LogY ^ 2) 2 4 = q11EdgeS003G030082E0LogH2 := by
  have hBridge1 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt2 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge6 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge8 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E0LogH2 = N3.frac (29575366984595403142003093408311569746398178747030806735278573942170945175392) (144409361783012185475922847947477101124717534896352797384686317905898822288585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082E0LogH3 = N3.frac (1221178734149827365256141809322226317697555776365935) (8330312769889296603529286651573629861530678609894453) := rfl
  have hInt19 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8330312769889296603529286651573629861530678609894453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28881872356602437095184569589495420224943506979270559476937263581179764457717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113577907737767836608961 : Int) * (1221178734149827365256141809322226317697555776365935 : Int) * (28881872356602437095184569589495420224943506979270559476937263581179764457717 : Int) = (138698925598593209363704763763229904290934353552049451668262072198236143535 : Int) * 3467081387507885226813889 * 8330312769889296603529286651573629861530678609894453 := rfl
  have hBridge23 : ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH3) = N3.frac (138698925598593209363704763763229904290934353552049451668262072198236143535) (28881872356602437095184569589495420224943506979270559476937263581179764457717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28881872356602437095184569589495420224943506979270559476937263581179764457717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (144409361783012185475922847947477101124717534896352797384686317905898822288585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28881872356602437095184569589495420224943506979270559476937263581179764457717 + (138698925598593209363704763763229904290934353552049451668262072198236143535 : Int) * 5) * (144409361783012185475922847947477101124717534896352797384686317905898822288585 : Int) = (29575366984595403142003093408311569746398178747030806735278573942170945175392 : Int) * 5 * 28881872356602437095184569589495420224943506979270559476937263581179764457717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH3)) = N3.frac (29575366984595403142003093408311569746398178747030806735278573942170945175392) (144409361783012185475922847947477101124717534896352797384686317905898822288585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144409361783012185475922847947477101124717534896352797384686317905898822288585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144409361783012185475922847947477101124717534896352797384686317905898822288585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29575366984595403142003093408311569746398178747030806735278573942170945175392 : Int) * 144409361783012185475922847947477101124717534896352797384686317905898822288585 = (29575366984595403142003093408311569746398178747030806735278573942170945175392 : Int) * 144409361783012185475922847947477101124717534896352797384686317905898822288585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH3)) = q11EdgeS003G030082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082E0LogY ^ 2) 2 3 q11EdgeS003G030082E0LogH3 q11EdgeS003G030082E0LogH2 q11EdgeS003G030082E0LogH3_exact hBridge32
theorem q11EdgeS003G030082E0LogH1_exact : hsum (q11EdgeS003G030082E0LogY ^ 2) 1 5 = q11EdgeS003G030082E0LogH1 := by
  have hBridge1 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt2 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge6 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge8 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E0LogH1 = N3.frac (170252111775945022488156956302816284961395778021063039030429090688627149004484203879292929409611940067) (500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082E0LogH2 = N3.frac (29575366984595403142003093408311569746398178747030806735278573942170945175392) (144409361783012185475922847947477101124717534896352797384686317905898822288585) := rfl
  have hInt19 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144409361783012185475922847947477101124717534896352797384686317905898822288585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113577907737767836608961 : Int) * (29575366984595403142003093408311569746398178747030806735278573942170945175392 : Int) * (500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 : Int) = (3359108302687001647830976102770948717593662921281716446388934528687840444036194295065957236663887712 : Int) * 3467081387507885226813889 * 144409361783012185475922847947477101124717534896352797384686317905898822288585 := rfl
  have hBridge23 : ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH2) = N3.frac (3359108302687001647830976102770948717593662921281716446388934528687840444036194295065957236663887712) (500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 + (3359108302687001647830976102770948717593662921281716446388934528687840444036194295065957236663887712 : Int) * 3) * (500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 : Int) = (170252111775945022488156956302816284961395778021063039030429090688627149004484203879292929409611940067 : Int) * 3 * 500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH2)) = N3.frac (170252111775945022488156956302816284961395778021063039030429090688627149004484203879292929409611940067) (500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170252111775945022488156956302816284961395778021063039030429090688627149004484203879292929409611940067 : Int) * 500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 = (170252111775945022488156956302816284961395778021063039030429090688627149004484203879292929409611940067 : Int) * 500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH2)) = q11EdgeS003G030082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082E0LogY ^ 2) 1 4 q11EdgeS003G030082E0LogH2 q11EdgeS003G030082E0LogH1 q11EdgeS003G030082E0LogH2_exact hBridge32
theorem q11EdgeS003G030082E0LogH0_exact : hsum (q11EdgeS003G030082E0LogY ^ 2) 0 6 = q11EdgeS003G030082E0LogH0 := by
  have hBridge1 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt2 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge6 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge8 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082E0LogH0 = N3.frac (1755231756785713602464176130335882150585696077438359351179340054267832331948752735344000293993625592177504625567541555486616172) (1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082E0LogH1 = N3.frac (170252111775945022488156956302816284961395778021063039030429090688627149004484203879292929409611940067) (500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065) := rfl
  have hInt19 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113577907737767836608961 : Int) * (170252111775945022488156956302816284961395778021063039030429090688627149004484203879292929409611940067 : Int) * (1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 : Int) = (19336878643448420784318771719614481970716787794916556284648020536875237987111780517896314239370924854187559978198981647140387 : Int) * 3467081387507885226813889 * 500679010419774062520977940600136008731406345299343967752120468479817925681344028752680916518844157065 := rfl
  have hBridge23 : ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH1) = N3.frac (19336878643448420784318771719614481970716787794916556284648020536875237987111780517896314239370924854187559978198981647140387) (1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 + (19336878643448420784318771719614481970716787794916556284648020536875237987111780517896314239370924854187559978198981647140387 : Int) * 1) * (1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 : Int) = (1755231756785713602464176130335882150585696077438359351179340054267832331948752735344000293993625592177504625567541555486616172 : Int) * 1 * 1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH1)) = N3.frac (1755231756785713602464176130335882150585696077438359351179340054267832331948752735344000293993625592177504625567541555486616172) (1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1755231756785713602464176130335882150585696077438359351179340054267832331948752735344000293993625592177504625567541555486616172 : Int) * 1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 = (1755231756785713602464176130335882150585696077438359351179340054267832331948752735344000293993625592177504625567541555486616172 : Int) * 1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082E0LogY ^ 2) * q11EdgeS003G030082E0LogH1)) = q11EdgeS003G030082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082E0LogY ^ 2) 0 5 q11EdgeS003G030082E0LogH1 q11EdgeS003G030082E0LogH0 q11EdgeS003G030082E0LogH1_exact hBridge32
theorem q11EdgeS003G030082E0LogP0_exact : (q11EdgeS003G030082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082E0LogP0 := by
  have hBridge1 : q11EdgeS003G030082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082E0LogP1_exact : (q11EdgeS003G030082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082E0LogP1 := by
  have hBridge1 : q11EdgeS003G030082E0LogP1 = N3.frac (113577907737767836608961) (3467081387507885226813889) := rfl
  have hBridge2 : q11EdgeS003G030082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt4 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge8 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge10 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (113577907737767836608961 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1 * 3467081387507885226813889 := rfl
  have hBridge15 : (q11EdgeS003G030082E0LogP0 * (q11EdgeS003G030082E0LogY ^ 2)) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113577907737767836608961 : Int) * 3467081387507885226813889 = (113577907737767836608961 : Int) * 3467081387507885226813889 := rfl
  have hBridge19 : (q11EdgeS003G030082E0LogP0 * (q11EdgeS003G030082E0LogY ^ 2)) = q11EdgeS003G030082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E0LogY ^ 2) 0 q11EdgeS003G030082E0LogP0 q11EdgeS003G030082E0LogP1 q11EdgeS003G030082E0LogP0_exact hBridge19
theorem q11EdgeS003G030082E0LogP2_exact : (q11EdgeS003G030082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082E0LogP2 := by
  have hBridge1 : q11EdgeS003G030082E0LogP2 = N3.frac (12899941126088903012228916383920574727625499521) (12020653347603602602495363133583881474070243304321) := rfl
  have hBridge2 : q11EdgeS003G030082E0LogP1 = N3.frac (113577907737767836608961) (3467081387507885226813889) := rfl
  have hBridge3 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt4 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge8 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge10 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge9.trans hBridge8
  have hInt11 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12020653347603602602495363133583881474070243304321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113577907737767836608961 : Int) * (113577907737767836608961 : Int) * (12020653347603602602495363133583881474070243304321 : Int) = (12899941126088903012228916383920574727625499521 : Int) * 3467081387507885226813889 * 3467081387507885226813889 := rfl
  have hBridge15 : (q11EdgeS003G030082E0LogP1 * (q11EdgeS003G030082E0LogY ^ 2)) = N3.frac (12899941126088903012228916383920574727625499521) (12020653347603602602495363133583881474070243304321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12020653347603602602495363133583881474070243304321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12020653347603602602495363133583881474070243304321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12899941126088903012228916383920574727625499521 : Int) * 12020653347603602602495363133583881474070243304321 = (12899941126088903012228916383920574727625499521 : Int) * 12020653347603602602495363133583881474070243304321 := rfl
  have hBridge19 : (q11EdgeS003G030082E0LogP1 * (q11EdgeS003G030082E0LogY ^ 2)) = q11EdgeS003G030082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E0LogY ^ 2) 1 q11EdgeS003G030082E0LogP1 q11EdgeS003G030082E0LogP2 q11EdgeS003G030082E0LogP1_exact hBridge19
theorem q11EdgeS003G030082E0LogP3_exact : (q11EdgeS003G030082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082E0LogP3 := by
  have hBridge1 : q11EdgeS003G030082E0LogP3 = N3.frac (1465148323041562357032529894793940976220760078169893853736758369807681) (41676583487160803889155223072864964249557730128817546142766614114256514369) := rfl
  have hBridge2 : q11EdgeS003G030082E0LogP2 = N3.frac (12899941126088903012228916383920574727625499521) (12020653347603602602495363133583881474070243304321) := rfl
  have hBridge3 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt4 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge8 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge10 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge9.trans hBridge8
  have hInt11 : (12020653347603602602495363133583881474070243304321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41676583487160803889155223072864964249557730128817546142766614114256514369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12899941126088903012228916383920574727625499521 : Int) * (113577907737767836608961 : Int) * (41676583487160803889155223072864964249557730128817546142766614114256514369 : Int) = (1465148323041562357032529894793940976220760078169893853736758369807681 : Int) * 12020653347603602602495363133583881474070243304321 * 3467081387507885226813889 := rfl
  have hBridge15 : (q11EdgeS003G030082E0LogP2 * (q11EdgeS003G030082E0LogY ^ 2)) = N3.frac (1465148323041562357032529894793940976220760078169893853736758369807681) (41676583487160803889155223072864964249557730128817546142766614114256514369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41676583487160803889155223072864964249557730128817546142766614114256514369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41676583487160803889155223072864964249557730128817546142766614114256514369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1465148323041562357032529894793940976220760078169893853736758369807681 : Int) * 41676583487160803889155223072864964249557730128817546142766614114256514369 = (1465148323041562357032529894793940976220760078169893853736758369807681 : Int) * 41676583487160803889155223072864964249557730128817546142766614114256514369 := rfl
  have hBridge19 : (q11EdgeS003G030082E0LogP2 * (q11EdgeS003G030082E0LogY ^ 2)) = q11EdgeS003G030082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E0LogY ^ 2) 2 q11EdgeS003G030082E0LogP2 q11EdgeS003G030082E0LogP3 q11EdgeS003G030082E0LogP2_exact hBridge19
theorem q11EdgeS003G030082E0LogP4_exact : (q11EdgeS003G030082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082E0LogP4 := by
  have hBridge1 : q11EdgeS003G030082E0LogP4 = N3.frac (166408481056559835123362062520287828949010636829423646286548851390973867716957661184771229441) (144496106903253697697251930909130161250045121298511967605229572432847886199522086220109932617271041) := rfl
  have hBridge2 : q11EdgeS003G030082E0LogP3 = N3.frac (1465148323041562357032529894793940976220760078169893853736758369807681) (41676583487160803889155223072864964249557730128817546142766614114256514369) := rfl
  have hBridge3 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt4 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge8 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge10 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge9.trans hBridge8
  have hInt11 : (41676583487160803889155223072864964249557730128817546142766614114256514369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144496106903253697697251930909130161250045121298511967605229572432847886199522086220109932617271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1465148323041562357032529894793940976220760078169893853736758369807681 : Int) * (113577907737767836608961 : Int) * (144496106903253697697251930909130161250045121298511967605229572432847886199522086220109932617271041 : Int) = (166408481056559835123362062520287828949010636829423646286548851390973867716957661184771229441 : Int) * 41676583487160803889155223072864964249557730128817546142766614114256514369 * 3467081387507885226813889 := rfl
  have hBridge15 : (q11EdgeS003G030082E0LogP3 * (q11EdgeS003G030082E0LogY ^ 2)) = N3.frac (166408481056559835123362062520287828949010636829423646286548851390973867716957661184771229441) (144496106903253697697251930909130161250045121298511967605229572432847886199522086220109932617271041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144496106903253697697251930909130161250045121298511967605229572432847886199522086220109932617271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144496106903253697697251930909130161250045121298511967605229572432847886199522086220109932617271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166408481056559835123362062520287828949010636829423646286548851390973867716957661184771229441 : Int) * 144496106903253697697251930909130161250045121298511967605229572432847886199522086220109932617271041 = (166408481056559835123362062520287828949010636829423646286548851390973867716957661184771229441 : Int) * 144496106903253697697251930909130161250045121298511967605229572432847886199522086220109932617271041 := rfl
  have hBridge19 : (q11EdgeS003G030082E0LogP3 * (q11EdgeS003G030082E0LogY ^ 2)) = q11EdgeS003G030082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E0LogY ^ 2) 3 q11EdgeS003G030082E0LogP3 q11EdgeS003G030082E0LogP4 q11EdgeS003G030082E0LogP3_exact hBridge19
theorem q11EdgeS003G030082E0LogP5_exact : (q11EdgeS003G030082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082E0LogP5 := by
  have hBridge1 : q11EdgeS003G030082E0LogP5 = N3.frac (18900327108224039756057968060420792316249780467089782240778791856580085652294374974970408168421680399485532327620801) (500979762811620543053349887046541895704178727169824760431368552303306520623850203413017021574099471088980394109478376288449) := rfl
  have hBridge2 : q11EdgeS003G030082E0LogP4 = N3.frac (166408481056559835123362062520287828949010636829423646286548851390973867716957661184771229441) (144496106903253697697251930909130161250045121298511967605229572432847886199522086220109932617271041) := rfl
  have hBridge3 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt4 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge8 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge10 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge9.trans hBridge8
  have hInt11 : (144496106903253697697251930909130161250045121298511967605229572432847886199522086220109932617271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (500979762811620543053349887046541895704178727169824760431368552303306520623850203413017021574099471088980394109478376288449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166408481056559835123362062520287828949010636829423646286548851390973867716957661184771229441 : Int) * (113577907737767836608961 : Int) * (500979762811620543053349887046541895704178727169824760431368552303306520623850203413017021574099471088980394109478376288449 : Int) = (18900327108224039756057968060420792316249780467089782240778791856580085652294374974970408168421680399485532327620801 : Int) * 144496106903253697697251930909130161250045121298511967605229572432847886199522086220109932617271041 * 3467081387507885226813889 := rfl
  have hBridge15 : (q11EdgeS003G030082E0LogP4 * (q11EdgeS003G030082E0LogY ^ 2)) = N3.frac (18900327108224039756057968060420792316249780467089782240778791856580085652294374974970408168421680399485532327620801) (500979762811620543053349887046541895704178727169824760431368552303306520623850203413017021574099471088980394109478376288449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (500979762811620543053349887046541895704178727169824760431368552303306520623850203413017021574099471088980394109478376288449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500979762811620543053349887046541895704178727169824760431368552303306520623850203413017021574099471088980394109478376288449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18900327108224039756057968060420792316249780467089782240778791856580085652294374974970408168421680399485532327620801 : Int) * 500979762811620543053349887046541895704178727169824760431368552303306520623850203413017021574099471088980394109478376288449 = (18900327108224039756057968060420792316249780467089782240778791856580085652294374974970408168421680399485532327620801 : Int) * 500979762811620543053349887046541895704178727169824760431368552303306520623850203413017021574099471088980394109478376288449 := rfl
  have hBridge19 : (q11EdgeS003G030082E0LogP4 * (q11EdgeS003G030082E0LogY ^ 2)) = q11EdgeS003G030082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E0LogY ^ 2) 4 q11EdgeS003G030082E0LogP4 q11EdgeS003G030082E0LogP5 q11EdgeS003G030082E0LogP4_exact hBridge19
theorem q11EdgeS003G030082E0LogP6_exact : (q11EdgeS003G030082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082E0LogP6 := by
  have hBridge1 : q11EdgeS003G030082E0LogP6 = N3.frac (2146659608511502364414004293131517590943913639268474128369105653569071412118730877693051345868345030782632051014300483651457634116926597761) (1736937611162284592591849754487498178916508612528458793889149107537532995329266440969338851328328657048773941517326436705664328863504207753503468161) := rfl
  have hBridge2 : q11EdgeS003G030082E0LogP5 = N3.frac (18900327108224039756057968060420792316249780467089782240778791856580085652294374974970408168421680399485532327620801) (500979762811620543053349887046541895704178727169824760431368552303306520623850203413017021574099471088980394109478376288449) := rfl
  have hBridge3 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hInt4 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge8 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge10 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge9.trans hBridge8
  have hInt11 : (500979762811620543053349887046541895704178727169824760431368552303306520623850203413017021574099471088980394109478376288449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1736937611162284592591849754487498178916508612528458793889149107537532995329266440969338851328328657048773941517326436705664328863504207753503468161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18900327108224039756057968060420792316249780467089782240778791856580085652294374974970408168421680399485532327620801 : Int) * (113577907737767836608961 : Int) * (1736937611162284592591849754487498178916508612528458793889149107537532995329266440969338851328328657048773941517326436705664328863504207753503468161 : Int) = (2146659608511502364414004293131517590943913639268474128369105653569071412118730877693051345868345030782632051014300483651457634116926597761 : Int) * 500979762811620543053349887046541895704178727169824760431368552303306520623850203413017021574099471088980394109478376288449 * 3467081387507885226813889 := rfl
  have hBridge15 : (q11EdgeS003G030082E0LogP5 * (q11EdgeS003G030082E0LogY ^ 2)) = N3.frac (2146659608511502364414004293131517590943913639268474128369105653569071412118730877693051345868345030782632051014300483651457634116926597761) (1736937611162284592591849754487498178916508612528458793889149107537532995329266440969338851328328657048773941517326436705664328863504207753503468161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1736937611162284592591849754487498178916508612528458793889149107537532995329266440969338851328328657048773941517326436705664328863504207753503468161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1736937611162284592591849754487498178916508612528458793889149107537532995329266440969338851328328657048773941517326436705664328863504207753503468161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2146659608511502364414004293131517590943913639268474128369105653569071412118730877693051345868345030782632051014300483651457634116926597761 : Int) * 1736937611162284592591849754487498178916508612528458793889149107537532995329266440969338851328328657048773941517326436705664328863504207753503468161 = (2146659608511502364414004293131517590943913639268474128369105653569071412118730877693051345868345030782632051014300483651457634116926597761 : Int) * 1736937611162284592591849754487498178916508612528458793889149107537532995329266440969338851328328657048773941517326436705664328863504207753503468161 := rfl
  have hBridge19 : (q11EdgeS003G030082E0LogP5 * (q11EdgeS003G030082E0LogY ^ 2)) = q11EdgeS003G030082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E0LogY ^ 2) 5 q11EdgeS003G030082E0LogP5 q11EdgeS003G030082E0LogP6 q11EdgeS003G030082E0LogP5_exact hBridge19
def q11EdgeS003G030082E0LogPositive : QI := ⟨((1883925852525 : Rat) / 1099511627776), ((235490731693 : Rat) / 137438953472)⟩
theorem q11EdgeS003G030082E0LogPositive_exact : logPos q11EdgeS003G030082E0LogArgument q11EdgeS003G030082E0LogK = q11EdgeS003G030082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082E0LogArgument q11EdgeS003G030082E0LogK q11EdgeS003G030082E0LogDown q11EdgeS003G030082E0LogUp q11EdgeS003G030082E0LogY q11EdgeS003G030082E0LogH0 q11EdgeS003G030082E0LogP6 q11EdgeS003G030082E0LogPositive
    q11EdgeS003G030082E0LogDown_exact q11EdgeS003G030082E0LogUp_exact q11EdgeS003G030082E0LogY_exact q11EdgeS003G030082E0LogH0_exact q11EdgeS003G030082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082E0LogDown = N3.frac (762498411807) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082E0LogUp = N3.frac (23828075369) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G030082E0LogY = N3.frac (-337013215969) (1862010039583) := rfl
  have hBridge7 : q11EdgeS003G030082E0LogH0 = N3.frac (1755231756785713602464176130335882150585696077438359351179340054267832331948752735344000293993625592177504625567541555486616172) (1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785) := rfl
  have hBridge8 : q11EdgeS003G030082E0LogP6 = N3.frac (2146659608511502364414004293131517590943913639268474128369105653569071412118730877693051345868345030782632051014300483651457634116926597761) (1736937611162284592591849754487498178916508612528458793889149107537532995329266440969338851328328657048773941517326436705664328863504207753503468161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (762498411807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 762498411806 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1862010039583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1862010039582 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-337013215969 : Int) * 1 < (0 : Int) * 1862010039583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337013215968 rfl
  have hBridge16 : q11EdgeS003G030082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G030082E0LogY) = N3.frac (337013215969) (1862010039583) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-337013215969) (1862010039583))
  have hInt18 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-337013215969 : Int) * (1755231756785713602464176130335882150585696077438359351179340054267832331948752735344000293993625592177504625567541555486616172 : Int) * (3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655 : Int) = (-591536299125270979561040400798541343725469371987929948304033644559857157856525904236667070588073235205842883359890361435593172863244050668 : Int) * 1862010039583 * 1735894878142265181679857358616267668614979289643442794894692033730957093961640954826103979754254667323317065589342573839475785 := rfl
  have hBridge22 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogH0) = N3.frac (-591536299125270979561040400798541343725469371987929948304033644559857157856525904236667070588073235205842883359890361435593172863244050668) (3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-591536299125270979561040400798541343725469371987929948304033644559857157856525904236667070588073235205842883359890361435593172863244050668 : Int) * (3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655 : Int) = (-1183072598250541959122080801597082687450938743975859896608067289119714315713051808473334141176146470411685766719780722871186345726488101336 : Int) * 1 * 3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogH0)) = N3.frac (-1183072598250541959122080801597082687450938743975859896608067289119714315713051808473334141176146470411685766719780722871186345726488101336) (3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1736937611162284592591849754487498178916508612528458793889149107537532995329266440969338851328328657048773941517326436705664328863504207753503468161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3234195270113486996888661189916455316002968617666275968523518968240150936291215959867672167451200994840620798806295925490646381107444599283188048257391390216863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (337013215969 : Int) * (2146659608511502364414004293131517590943913639268474128369105653569071412118730877693051345868345030782632051014300483651457634116926597761 : Int) * (3234195270113486996888661189916455316002968617666275968523518968240150936291215959867672167451200994840620798806295925490646381107444599283188048257391390216863 : Int) = (723452658255215936958910968969225321197503765876871030597146433373652359471153653154157237715734679699755128502743874404289845368301566089748284845409 : Int) * 1862010039583 * 1736937611162284592591849754487498178916508612528458793889149107537532995329266440969338851328328657048773941517326436705664328863504207753503468161 := rfl
  have hBridge32 : ((-q11EdgeS003G030082E0LogY) * q11EdgeS003G030082E0LogP6) = N3.frac (723452658255215936958910968969225321197503765876871030597146433373652359471153653154157237715734679699755128502743874404289845368301566089748284845409) (3234195270113486996888661189916455316002968617666275968523518968240150936291215959867672167451200994840620798806295925490646381107444599283188048257391390216863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1862010039583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-337013215969 : Int) * (-337013215969 : Int) * (3467081387507885226813889 : Int) = (113577907737767836608961 : Int) * 1862010039583 * 1862010039583 := rfl
  have hBridge37 : (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) = N3.frac (113577907737767836608961) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G030082E0LogY ^ 2) = (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogY) := pow_two q11EdgeS003G030082E0LogY
  have hBridge39 : (q11EdgeS003G030082E0LogY ^ 2) = N3.frac (113577907737767836608961) (3467081387507885226813889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3467081387507885226813889 - (113577907737767836608961 : Int) * 1) * (3467081387507885226813889 : Int) = (3353503479770117390204928 : Int) * 1 * 3467081387507885226813889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G030082E0LogY ^ 2)) = N3.frac (3353503479770117390204928) (3467081387507885226813889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3234195270113486996888661189916455316002968617666275968523518968240150936291215959867672167451200994840620798806295925490646381107444599283188048257391390216863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3467081387507885226813889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3128246464493174940450697224248788192733448542888655026587243795196955086903218748089337161690814373116412438735324626282238637397832759166589038265031538507776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3353503479770117390204928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (723452658255215936958910968969225321197503765876871030597146433373652359471153653154157237715734679699755128502743874404289845368301566089748284845409 : Int) * 3467081387507885226813889 * (3128246464493174940450697224248788192733448542888655026587243795196955086903218748089337161690814373116412438735324626282238637397832759166589038265031538507776 : Int) = (723452658255215936958910968969225321197503765876871030597146433373652359471153653154157237715734679699755128502743874404289845368301566089748284845409 : Int) * 3234195270113486996888661189916455316002968617666275968523518968240150936291215959867672167451200994840620798806295925490646381107444599283188048257391390216863 * (3353503479770117390204928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G030082E0LogY) * q11EdgeS003G030082E0LogP6) / ((1 : Rat) - (q11EdgeS003G030082E0LogY ^ 2))) = N3.frac (723452658255215936958910968969225321197503765876871030597146433373652359471153653154157237715734679699755128502743874404289845368301566089748284845409) (3128246464493174940450697224248788192733448542888655026587243795196955086903218748089337161690814373116412438735324626282238637397832759166589038265031538507776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3128246464493174940450697224248788192733448542888655026587243795196955086903218748089337161690814373116412438735324626282238637397832759166589038265031538507776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1564123232246587470225348612124394096366724271444327513293621897598477543451609374044668580845407186558206219367662313141119318698916379583294519132515769253888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (723452658255215936958910968969225321197503765876871030597146433373652359471153653154157237715734679699755128502743874404289845368301566089748284845409 : Int) * (1564123232246587470225348612124394096366724271444327513293621897598477543451609374044668580845407186558206219367662313141119318698916379583294519132515769253888 : Int) = (723452658255215936958910968969225321197503765876871030597146433373652359471153653154157237715734679699755128502743874404289845368301566089748284845409 : Int) * 1 * 3128246464493174940450697224248788192733448542888655026587243795196955086903218748089337161690814373116412438735324626282238637397832759166589038265031538507776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G030082E0LogY) * q11EdgeS003G030082E0LogP6) / ((1 : Rat) - (q11EdgeS003G030082E0LogY ^ 2)))) = N3.frac (723452658255215936958910968969225321197503765876871030597146433373652359471153653154157237715734679699755128502743874404289845368301566089748284845409) (1564123232246587470225348612124394096366724271444327513293621897598477543451609374044668580845407186558206219367662313141119318698916379583294519132515769253888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G030082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G030082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G030082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G030082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((23828075369 : Int) * 1099511627776 - (762498411807 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G030082E0LogUp - q11EdgeS003G030082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (762498411807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (762498411807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (762498411807 : Int) = (1 : Int) * 1099511627776 * (762498411807 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G030082E0LogUp - q11EdgeS003G030082E0LogDown) / q11EdgeS003G030082E0LogDown) = N3.frac (1) (762498411807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1564123232246587470225348612124394096366724271444327513293621897598477543451609374044668580845407186558206219367662313141119318698916379583294519132515769253888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1183072598250541959122080801597082687450938743975859896608067289119714315713051808473334141176146470411685766719780722871186345726488101336 : Int) * 1564123232246587470225348612124394096366724271444327513293621897598477543451609374044668580845407186558206219367662313141119318698916379583294519132515769253888 - (723452658255215936958910968969225321197503765876871030597146433373652359471153653154157237715734679699755128502743874404289845368301566089748284845409 : Int) * 3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655) * (164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240 : Int) = (-60112698182839295106783194516046199764668895773048897156863085107185533924887609944620587886192458365401348184893562497645237293106451779329962831362563646201033 : Int) * 3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655 * 1564123232246587470225348612124394096366724271444327513293621897598477543451609374044668580845407186558206219367662313141119318698916379583294519132515769253888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082E0LogY) * q11EdgeS003G030082E0LogP6) / ((1 : Rat) - (q11EdgeS003G030082E0LogY ^ 2))))) = N3.frac (-60112698182839295106783194516046199764668895773048897156863085107185533924887609944620587886192458365401348184893562497645237293106451779329962831362563646201033) (164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G030082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15662473620022934377065811564737451564646344041982115640242605137619032102815531184643764590145850619183697989807562149030449720705625520348160220042625024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-60112698182839295106783194516046199764668895773048897156863085107185533924887609944620587886192458365401348184893562497645237293106451779329962831362563646201033 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240) * (15662473620022934377065811564737451564646344041982115640242605137619032102815531184643764590145850619183697989807562149030449720705625520348160220042625024000000000000000000000 : Int) = (26836404656254802274996490747983063657119617058507515163858013154928135913808283900171307631717593162737252532507721014635008468509677268325199637138030294130644619374001387399 : Int) * 164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082E0LogY) * q11EdgeS003G030082E0LogP6) / ((1 : Rat) - (q11EdgeS003G030082E0LogY ^ 2))))) + ((q11EdgeS003G030082E0LogK : Rat) * L2.lo)) = N3.frac (26836404656254802274996490747983063657119617058507515163858013154928135913808283900171307631717593162737252532507721014635008468509677268325199637138030294130644619374001387399) (15662473620022934377065811564737451564646344041982115640242605137619032102815531184643764590145850619183697989807562149030449720705625520348160220042625024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1564123232246587470225348612124394096366724271444327513293621897598477543451609374044668580845407186558206219367662313141119318698916379583294519132515769253888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1183072598250541959122080801597082687450938743975859896608067289119714315713051808473334141176146470411685766719780722871186345726488101336 : Int) * 1564123232246587470225348612124394096366724271444327513293621897598477543451609374044668580845407186558206219367662313141119318698916379583294519132515769253888 + (723452658255215936958910968969225321197503765876871030597146433373652359471153653154157237715734679699755128502743874404289845368301566089748284845409 : Int) * 3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655) * (164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240 : Int) = (-60112698030914236873187847754674896281131578321573106322720168681784782916420614455678320723819438445097065447944985512069023668205584251986633952515423828665143 : Int) * 3232253690761606152444993886750870387745500713895712140478261664043974189699989724579387786223893563715352105956871173137789406715819997655 * 1564123232246587470225348612124394096366724271444327513293621897598477543451609374044668580845407186558206219367662313141119318698916379583294519132515769253888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082E0LogY) * q11EdgeS003G030082E0LogP6) / ((1 : Rat) - (q11EdgeS003G030082E0LogY ^ 2))))) = N3.frac (-60112698030914236873187847754674896281131578321573106322720168681784782916420614455678320723819438445097065447944985512069023668205584251986633952515423828665143) (164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (762498411807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-60112698030914236873187847754674896281131578321573106322720168681784782916420614455678320723819438445097065447944985512069023668205584251986633952515423828665143 : Int) * 762498411807 + (1 : Int) * 164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240) * (164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240 : Int) = (-60112698030698848963071830947775562242905892351887357730431947801913026633912987273123098522900483500747455367907092399078621907622029006161397555432256461824823 : Int) * 164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240 * 762498411807 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082E0LogY) * q11EdgeS003G030082E0LogP6) / ((1 : Rat) - (q11EdgeS003G030082E0LogY ^ 2))))) + ((q11EdgeS003G030082E0LogUp - q11EdgeS003G030082E0LogDown) / q11EdgeS003G030082E0LogDown)) = N3.frac (-60112698030698848963071830947775562242905892351887357730431947801913026633912987273123098522900483500747455367907092399078621907622029006161397555432256461824823) (164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G030082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15662473620022934377065811564737451564646344041982115640242605137619032102815531184643764590145850619183697989807562149030449720705625520348160220042625024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-60112698030698848963071830947775562242905892351887357730431947801913026633912987273123098522900483500747455367907092399078621907622029006161397555432256461824823 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240) * (15662473620022934377065811564737451564646344041982115640242605137619032102815531184643764590145850619183697989807562149030449720705625520348160220042625024000000000000000000000 : Int) = (26836404670764045872428061028671188559356935882701538636337514445323631372188230949239854860481100225408719686052411467433131861052062026493231125682538831799344625241648793721 : Int) * 164232939385891684373661604273061380118506048501654388895830299247840142062418984274690200988767754588611653033604542879817528463386219856245924508914155771658240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082E0LogY) * q11EdgeS003G030082E0LogP6) / ((1 : Rat) - (q11EdgeS003G030082E0LogY ^ 2))))) + ((q11EdgeS003G030082E0LogUp - q11EdgeS003G030082E0LogDown) / q11EdgeS003G030082E0LogDown)) + ((q11EdgeS003G030082E0LogK : Rat) * L2.hi)) = N3.frac (26836404670764045872428061028671188559356935882701538636337514445323631372188230949239854860481100225408719686052411467433131861052062026493231125682538831799344625241648793721) (15662473620022934377065811564737451564646344041982115640242605137619032102815531184643764590145850619183697989807562149030449720705625520348160220042625024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15662473620022934377065811564737451564646344041982115640242605137619032102815531184643764590145850619183697989807562149030449720705625520348160220042625024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1883925852525 : Int) * 15662473620022934377065811564737451564646344041982115640242605137619032102815531184643764590145850619183697989807562149030449720705625520348160220042625024000000000000000000000 ≤ (26836404656254802274996490747983063657119617058507515163858013154928135913808283900171307631717593162737252532507721014635008468509677268325199637138030294130644619374001387399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2113832832580666873574443796758834125763428595341326400375991930618426429760945484333543261217244781202405785309387462126387119360900990706290515886538652084211593556864794624 rfl
  have hInt115 : (26836404656254802274996490747983063657119617058507515163858013154928135913808283900171307631717593162737252532507721014635008468509677268325199637138030294130644619374001387399 : Int) * 1099511627776 < ((1883925852525 : Int)+1) * 15662473620022934377065811564737451564646344041982115640242605137619032102815531184643764590145850619183697989807562149030449720705625520348160220042625024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13548640787442267503491367767978617438882915446640789239866613207000605673054585700310221328928605837981292204498174686904062601344724529641869704156086371915788406443135205375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082E0LogY) * q11EdgeS003G030082E0LogP6) / ((1 : Rat) - (q11EdgeS003G030082E0LogY ^ 2))))) + ((q11EdgeS003G030082E0LogK : Rat) * L2.lo))) = N3.frac (1883925852525) 1099511627776 := root129_rdn_cert (1883925852525 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15662473620022934377065811564737451564646344041982115640242605137619032102815531184643764590145850619183697989807562149030449720705625520348160220042625024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1883925853544 : Int)-1) * 15662473620022934377065811564737451564646344041982115640242605137619032102815531184643764590145850619183697989807562149030449720705625520348160220042625024000000000000000000000 < (26836404670764045872428061028671188559356935882701538636337514445323631372188230949239854860481100225408719686052411467433131861052062026493231125682538831799344625241648793721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10797733259725363111723699546188425959242313334236007228847648095794585561596307618278688717118611556237780279322265001509455967258534971476065790536019877441962534283557994495 rfl
  have hInt119 : (26836404670764045872428061028671188559356935882701538636337514445323631372188230949239854860481100225408719686052411467433131861052062026493231125682538831799344625241648793721 : Int) * 1099511627776 ≤ (1883925853544 : Int) * 15662473620022934377065811564737451564646344041982115640242605137619032102815531184643764590145850619183697989807562149030449720705625520348160220042625024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4864740360297571265342112018549025605404030707746108411394957041824446541219223566365075873027239062945917710485297147520993753447090548872094429506605146558037465716442005504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082E0LogY) * q11EdgeS003G030082E0LogP6) / ((1 : Rat) - (q11EdgeS003G030082E0LogY ^ 2))))) + ((q11EdgeS003G030082E0LogUp - q11EdgeS003G030082E0LogDown) / q11EdgeS003G030082E0LogDown)) + ((q11EdgeS003G030082E0LogK : Rat) * L2.hi))) = N3.frac (1883925853544) 1099511627776 := root129_rup_cert (1883925853544 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G030082E0LogPositive.lo = N3.frac (1883925852525) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G030082E0LogPositive.hi = N3.frac (235490731693) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1883925852525 : Int) * 1099511627776 = (1883925852525 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082E0LogY) * q11EdgeS003G030082E0LogP6) / ((1 : Rat) - (q11EdgeS003G030082E0LogY ^ 2))))) + ((q11EdgeS003G030082E0LogK : Rat) * L2.lo))) = q11EdgeS003G030082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1883925853544 : Int) * 137438953472 = (235490731693 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G030082E0LogY * q11EdgeS003G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082E0LogY) * q11EdgeS003G030082E0LogP6) / ((1 : Rat) - (q11EdgeS003G030082E0LogY ^ 2))))) + ((q11EdgeS003G030082E0LogUp - q11EdgeS003G030082E0LogDown) / q11EdgeS003G030082E0LogDown)) + ((q11EdgeS003G030082E0LogK : Rat) * L2.hi))) = q11EdgeS003G030082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G030082E0LogValue : QI := ⟨((1883925852525 : Rat) / 1099511627776), ((235490731693 : Rat) / 137438953472)⟩
theorem q11EdgeS003G030082E0LogValue_exact : logI q11EdgeS003G030082E0LogArgument = q11EdgeS003G030082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082E0LogArgument q11EdgeS003G030082E0LogK q11EdgeS003G030082E0LogPositive q11EdgeS003G030082E0LogValue q11EdgeS003G030082E0LogK_exact q11EdgeS003G030082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082E0LogArgument = N3.frac (554408024878641821733159141924705361) (99931039272867182911115034025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt7 : (0 : Int) * 99931039272867182911115034025000000 < (554408024878641821733159141924705361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554408024878641821733159141924705360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082E0LogPositive.lo = N3.frac (1883925852525) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G030082E0LogPositive.hi = N3.frac (235490731693) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G030082E0LogValue.lo = N3.frac (1883925852525) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G030082E0LogValue.hi = N3.frac (235490731693) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1883925852525 : Int) * 1099511627776 = (1883925852525 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G030082E0LogPositive.lo = q11EdgeS003G030082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (235490731693 : Int) * 137438953472 = (235490731693 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G030082E0LogPositive.hi = q11EdgeS003G030082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082E0AtanMagnitude : Rat := ((732731371992277481 : Rat) / 132335790234375000)
def q11EdgeS003G030082E0AtanReduced : Rat := ((132335790234375000 : Rat) / 732731371992277481)
def q11EdgeS003G030082E0AtanRatio : Rat := ((-203388211054777481 : Rat) / 3063261278203484924)
def q11EdgeS003G030082E0AtanDown : Rat := ((-36501571805 : Rat) / 549755813888)
def q11EdgeS003G030082E0AtanUp : Rat := ((-73003143609 : Rat) / 1099511627776)
def q11EdgeS003G030082E0AtanIndex : Nat := 1
theorem q11EdgeS003G030082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082E0AtanArgument = q11EdgeS003G030082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082E0AtanArgument = N3.frac (732731371992277481) (132335790234375000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (0 : Int) * 132335790234375000 ≤ (732731371992277481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 732731371992277481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082E0AtanMagnitude = N3.frac (732731371992277481) (132335790234375000) := rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (732731371992277481 : Int) * 132335790234375000 = (732731371992277481 : Int) * 132335790234375000 := rfl
  have hBridge11 : q11EdgeS003G030082E0AtanArgument = q11EdgeS003G030082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082E0AtanMagnitude = q11EdgeS003G030082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G030082E0AtanMagnitude = N3.frac (732731371992277481) (132335790234375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (1 : Int) * 132335790234375000 < (732731371992277481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 600395581757902480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (732731371992277481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (732731371992277481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 132335790234375000 * (732731371992277481 : Int) = (132335790234375000 : Int) * 1 * (732731371992277481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082E0AtanMagnitude) = N3.frac (132335790234375000) (732731371992277481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082E0AtanReduced = N3.frac (132335790234375000) (732731371992277481) := rfl
  have hInt14 : (732731371992277481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (732731371992277481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (132335790234375000 : Int) * 732731371992277481 = (132335790234375000 : Int) * 732731371992277481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082E0AtanMagnitude) = q11EdgeS003G030082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082E0AtanIndex_exact : atIdx q11EdgeS003G030082E0AtanReduced = q11EdgeS003G030082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G030082E0AtanReduced = N3.frac (132335790234375000) (732731371992277481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (732731371992277481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732731371992277480 rfl
  have hInt12 : (1 : Int) * 732731371992277481 ≤ (132335790234375000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325954949882722519 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (732731371992277481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732731371992277480 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (132335790234375000 : Int) * 8 < (3 : Int) * 732731371992277481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139507794101832442 rfl
  have hBridge25 : q11EdgeS003G030082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G030082E0AtanIndex]
theorem q11EdgeS003G030082E0AtanRatio_exact : (q11EdgeS003G030082E0AtanReduced - (q11EdgeS003G030082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082E0AtanReduced * ((q11EdgeS003G030082E0AtanIndex : Rat) / 4)) = q11EdgeS003G030082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G030082E0AtanReduced = N3.frac (132335790234375000) (732731371992277481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G030082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G030082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (732731371992277481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2930925487969109924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((132335790234375000 : Int) * 4 - (1 : Int) * 732731371992277481) * (2930925487969109924 : Int) = (-203388211054777481 : Int) * 732731371992277481 * 4 := rfl
  have hBridge16 : (q11EdgeS003G030082E0AtanReduced - ((q11EdgeS003G030082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-203388211054777481) (2930925487969109924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (732731371992277481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (732731371992277481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132335790234375000 : Int) * (1 : Int) * (732731371992277481 : Int) = (33083947558593750 : Int) * 732731371992277481 * 4 := rfl
  have hBridge22 : (q11EdgeS003G030082E0AtanReduced * ((q11EdgeS003G030082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (33083947558593750) (732731371992277481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (732731371992277481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (732731371992277481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 732731371992277481 + (33083947558593750 : Int) * 1) * (732731371992277481 : Int) = (765815319550871231 : Int) * 1 * 732731371992277481 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082E0AtanReduced * ((q11EdgeS003G030082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (765815319550871231) (732731371992277481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2930925487969109924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (732731371992277481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3063261278203484924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (765815319550871231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-203388211054777481 : Int) * 732731371992277481 * (3063261278203484924 : Int) = (-203388211054777481 : Int) * 2930925487969109924 * (765815319550871231 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082E0AtanReduced - ((q11EdgeS003G030082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082E0AtanReduced * ((q11EdgeS003G030082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-203388211054777481) (3063261278203484924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082E0AtanRatio = N3.frac (-203388211054777481) (3063261278203484924) := rfl
  have hInt35 : (3063261278203484924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3063261278203484924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-203388211054777481 : Int) * 3063261278203484924 = (-203388211054777481 : Int) * 3063261278203484924 := rfl
  have hBridge38 : ((q11EdgeS003G030082E0AtanReduced - ((q11EdgeS003G030082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082E0AtanReduced * ((q11EdgeS003G030082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082E0AtanDown_exact : rdn q11EdgeS003G030082E0AtanRatio = q11EdgeS003G030082E0AtanDown := by
  have hBridge1 : q11EdgeS003G030082E0AtanRatio = N3.frac (-203388211054777481) (3063261278203484924) := rfl
  have hInt2 : 0 < (3063261278203484924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-73003143610 : Int) * 3063261278203484924 ≤ (-203388211054777481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354146673463023384 rfl
  have hInt4 : (-203388211054777481 : Int) * 1099511627776 < ((-73003143610 : Int)+1) * 3063261278203484924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2709114604740461539 rfl
  have hBridge5 : (rdn q11EdgeS003G030082E0AtanRatio) = N3.frac (-73003143610) 1099511627776 := root129_rdn_cert (-73003143610 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73003143610 : Int) * 549755813888 = (-36501571805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082E0AtanRatio) = q11EdgeS003G030082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082E0AtanUp_exact : rup q11EdgeS003G030082E0AtanRatio = q11EdgeS003G030082E0AtanUp := by
  have hBridge1 : q11EdgeS003G030082E0AtanRatio = N3.frac (-203388211054777481) (3063261278203484924) := rfl
  have hInt2 : 0 < (3063261278203484924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-73003143609 : Int)-1) * 3063261278203484924 < (-203388211054777481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354146673463023383 rfl
  have hInt4 : (-203388211054777481 : Int) * 1099511627776 ≤ (-73003143609 : Int) * 3063261278203484924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2709114604740461540 rfl
  have hBridge5 : (rup q11EdgeS003G030082E0AtanRatio) = N3.frac (-73003143609) 1099511627776 := root129_rup_cert (-73003143609 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082E0AtanUp = N3.frac (-73003143609) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-73003143609 : Int) * 1099511627776 = (-73003143609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082E0AtanRatio) = q11EdgeS003G030082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082E0AtanH0 : Rat := ((1744996557439391264077048744923975408859005836897191942146151044927854526710023461364817142756719486597722352742963580457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G030082E0AtanH1 : Rat := ((1922312485509476188988948030538774283417847036364971072029703067752652021910638271956895784741791 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G030082E0AtanH2 : Rat := ((19071603540884353319187704595367093621928119091968148850092629268035608637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G030082E0AtanH3 : Rat := ((9012146663117423266939396469726646802718300297839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G030082E0AtanH4 : Rat := ((3312554721242110091819759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G030082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082E0AtanP1 : Rat := ((1332364744235570958025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G030082E0AtanP2 : Rat := ((1775195811681918414421121417464816311900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G030082E0AtanP3 : Rat := ((2365208313599636015698960353028499662519533126890077439846265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G030082E0AtanP4 : Rat := ((3151320169813025146913286184338464607916340025236533148258164530180149101999875390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G030082E0AtanP5 : Rat := ((4198707892057327289179042956176634404725123609685635246323126221128199810570505612657432214200152353515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G030082E0AtanP6 : Rat := ((5594210366720834147570322416204168082372339566428430280964880272950207034415788230278600360752490028088470102143634258056640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G030082E0AtanH6_exact : hsum (-q11EdgeS003G030082E0AtanDown ^ 2) 6 0 = q11EdgeS003G030082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge8 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (-1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082E0AtanH5_exact : hsum (-q11EdgeS003G030082E0AtanDown ^ 2) 5 1 = q11EdgeS003G030082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge8 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (-1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1332364744235570958025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH6)) = q11EdgeS003G030082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082E0AtanDown ^ 2) 5 0 q11EdgeS003G030082E0AtanH6 q11EdgeS003G030082E0AtanH5 q11EdgeS003G030082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_266be3e6c93f0e98 : q11EdgeS003G030082E0AtanH4 = N3.frac (3312554721242110091819759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanH4_exact : hsum (-q11EdgeS003G030082E0AtanDown ^ 2) 4 2 = q11EdgeS003G030082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge8 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (-1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E0AtanH4 = N3.frac (3312554721242110091819759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_266be3e6c93f0e98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1332364744235570958025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1332364744235570958025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH5) = N3.frac (-1332364744235570958025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1332364744235570958025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312554721242110091819759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH5)) = N3.frac (3312554721242110091819759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312554721242110091819759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312554721242110091819759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH5)) = q11EdgeS003G030082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082E0AtanDown ^ 2) 4 1 q11EdgeS003G030082E0AtanH5 q11EdgeS003G030082E0AtanH4 q11EdgeS003G030082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9feb354723a04c5e : q11EdgeS003G030082E0AtanH3 = N3.frac (9012146663117423266939396469726646802718300297839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanH3_exact : hsum (-q11EdgeS003G030082E0AtanDown ^ 2) 3 3 = q11EdgeS003G030082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge8 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (-1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E0AtanH3 = N3.frac (9012146663117423266939396469726646802718300297839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9feb354723a04c5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082E0AtanH4 = N3.frac (3312554721242110091819759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_266be3e6c93f0e98
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1332364744235570958025 : Int) * (3312554721242110091819759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4413531123934077063700490386479197343254615975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH4) = N3.frac (-4413531123934077063700490386479197343254615975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4413531123934077063700490386479197343254615975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9012146663117423266939396469726646802718300297839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH4)) = N3.frac (9012146663117423266939396469726646802718300297839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9012146663117423266939396469726646802718300297839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9012146663117423266939396469726646802718300297839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH4)) = q11EdgeS003G030082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082E0AtanDown ^ 2) 3 2 q11EdgeS003G030082E0AtanH4 q11EdgeS003G030082E0AtanH3 q11EdgeS003G030082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c4b4a5d7cb7ef40a : q11EdgeS003G030082E0AtanH2 = N3.frac (19071603540884353319187704595367093621928119091968148850092629268035608637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanH2_exact : hsum (-q11EdgeS003G030082E0AtanDown ^ 2) 2 4 = q11EdgeS003G030082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge8 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (-1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E0AtanH2 = N3.frac (19071603540884353319187704595367093621928119091968148850092629268035608637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c4b4a5d7cb7ef40a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082E0AtanH3 = N3.frac (9012146663117423266939396469726646802718300297839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9feb354723a04c5e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1332364744235570958025 : Int) * (9012146663117423266939396469726646802718300297839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12007466483817899916287730972964186453270995777632536163577576067207975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH3) = N3.frac (-12007466483817899916287730972964186453270995777632536163577576067207975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12007466483817899916287730972964186453270995777632536163577576067207975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19071603540884353319187704595367093621928119091968148850092629268035608637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH3)) = N3.frac (19071603540884353319187704595367093621928119091968148850092629268035608637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19071603540884353319187704595367093621928119091968148850092629268035608637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19071603540884353319187704595367093621928119091968148850092629268035608637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH3)) = q11EdgeS003G030082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082E0AtanDown ^ 2) 2 3 q11EdgeS003G030082E0AtanH3 q11EdgeS003G030082E0AtanH2 q11EdgeS003G030082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_444bace68d53d034 : q11EdgeS003G030082E0AtanH1 = N3.frac (1922312485509476188988948030538774283417847036364971072029703067752652021910638271956895784741791) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanH1_exact : hsum (-q11EdgeS003G030082E0AtanDown ^ 2) 1 5 = q11EdgeS003G030082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge8 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (-1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E0AtanH1 = N3.frac (1922312485509476188988948030538774283417847036364971072029703067752652021910638271956895784741791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_444bace68d53d034
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082E0AtanH2 = N3.frac (19071603540884353319187704595367093621928119091968148850092629268035608637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c4b4a5d7cb7ef40a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1332364744235570958025 : Int) * (19071603540884353319187704595367093621928119091968148850092629268035608637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-5082066434782518172184837137657507493187122480289825852197758055679058774236599352886410892385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH2) = N3.frac (-5082066434782518172184837137657507493187122480289825852197758055679058774236599352886410892385) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-5082066434782518172184837137657507493187122480289825852197758055679058774236599352886410892385 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1922312485509476188988948030538774283417847036364971072029703067752652021910638271956895784741791 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH2)) = N3.frac (1922312485509476188988948030538774283417847036364971072029703067752652021910638271956895784741791) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1922312485509476188988948030538774283417847036364971072029703067752652021910638271956895784741791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1922312485509476188988948030538774283417847036364971072029703067752652021910638271956895784741791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH2)) = q11EdgeS003G030082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082E0AtanDown ^ 2) 1 4 q11EdgeS003G030082E0AtanH2 q11EdgeS003G030082E0AtanH1 q11EdgeS003G030082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_af8fe17b1b703bdb : q11EdgeS003G030082E0AtanH0 = N3.frac (1744996557439391264077048744923975408859005836897191942146151044927854526710023461364817142756719486597722352742963580457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanH0_exact : hsum (-q11EdgeS003G030082E0AtanDown ^ 2) 0 6 = q11EdgeS003G030082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge8 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (-1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082E0AtanH0 = N3.frac (1744996557439391264077048744923975408859005836897191942146151044927854526710023461364817142756719486597722352742963580457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af8fe17b1b703bdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082E0AtanH1 = N3.frac (1922312485509476188988948030538774283417847036364971072029703067752652021910638271956895784741791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_444bace68d53d034
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1332364744235570958025 : Int) * (1922312485509476188988948030538774283417847036364971072029703067752652021910638271956895784741791 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2561221383096677945951241597594150623890759226491548470691664137251725299420823672628394179936291903333211883124322775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH1) = N3.frac (-2561221383096677945951241597594150623890759226491548470691664137251725299420823672628394179936291903333211883124322775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2561221383096677945951241597594150623890759226491548470691664137251725299420823672628394179936291903333211883124322775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1744996557439391264077048744923975408859005836897191942146151044927854526710023461364817142756719486597722352742963580457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH1)) = N3.frac (1744996557439391264077048744923975408859005836897191942146151044927854526710023461364817142756719486597722352742963580457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1744996557439391264077048744923975408859005836897191942146151044927854526710023461364817142756719486597722352742963580457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1744996557439391264077048744923975408859005836897191942146151044927854526710023461364817142756719486597722352742963580457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082E0AtanDown ^ 2)) * q11EdgeS003G030082E0AtanH1)) = q11EdgeS003G030082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082E0AtanDown ^ 2) 0 5 q11EdgeS003G030082E0AtanH1 q11EdgeS003G030082E0AtanH0 q11EdgeS003G030082E0AtanH1_exact hBridge33
theorem q11EdgeS003G030082E0AtanP0_exact : (q11EdgeS003G030082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G030082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d137e83cc48627df : q11EdgeS003G030082E0AtanP1 = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanP1_exact : (q11EdgeS003G030082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G030082E0AtanP1 = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d137e83cc48627df
  have hBridge2 : q11EdgeS003G030082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge10 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1332364744235570958025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E0AtanP0 * (q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1332364744235570958025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1332364744235570958025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082E0AtanP0 * (q11EdgeS003G030082E0AtanDown ^ 2)) = q11EdgeS003G030082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E0AtanDown ^ 2) 0 q11EdgeS003G030082E0AtanP0 q11EdgeS003G030082E0AtanP1 q11EdgeS003G030082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b7c62cd05df2a9eb : q11EdgeS003G030082E0AtanP2 = N3.frac (1775195811681918414421121417464816311900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanP2_exact : (q11EdgeS003G030082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G030082E0AtanP2 = N3.frac (1775195811681918414421121417464816311900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b7c62cd05df2a9eb
  have hBridge2 : q11EdgeS003G030082E0AtanP1 = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d137e83cc48627df
  have hBridge3 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge10 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1332364744235570958025 : Int) * (1332364744235570958025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1775195811681918414421121417464816311900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E0AtanP1 * (q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (1775195811681918414421121417464816311900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1775195811681918414421121417464816311900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1775195811681918414421121417464816311900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082E0AtanP1 * (q11EdgeS003G030082E0AtanDown ^ 2)) = q11EdgeS003G030082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E0AtanDown ^ 2) 1 q11EdgeS003G030082E0AtanP1 q11EdgeS003G030082E0AtanP2 q11EdgeS003G030082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_288a1fee3c48745b : q11EdgeS003G030082E0AtanP3 = N3.frac (2365208313599636015698960353028499662519533126890077439846265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanP3_exact : (q11EdgeS003G030082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G030082E0AtanP3 = N3.frac (2365208313599636015698960353028499662519533126890077439846265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_288a1fee3c48745b
  have hBridge2 : q11EdgeS003G030082E0AtanP2 = N3.frac (1775195811681918414421121417464816311900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b7c62cd05df2a9eb
  have hBridge3 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge10 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1775195811681918414421121417464816311900625 : Int) * (1332364744235570958025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2365208313599636015698960353028499662519533126890077439846265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E0AtanP2 * (q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (2365208313599636015698960353028499662519533126890077439846265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2365208313599636015698960353028499662519533126890077439846265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2365208313599636015698960353028499662519533126890077439846265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082E0AtanP2 * (q11EdgeS003G030082E0AtanDown ^ 2)) = q11EdgeS003G030082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E0AtanDown ^ 2) 2 q11EdgeS003G030082E0AtanP2 q11EdgeS003G030082E0AtanP3 q11EdgeS003G030082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d7dba738f3d72b12 : q11EdgeS003G030082E0AtanP4 = N3.frac (3151320169813025146913286184338464607916340025236533148258164530180149101999875390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanP4_exact : (q11EdgeS003G030082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G030082E0AtanP4 = N3.frac (3151320169813025146913286184338464607916340025236533148258164530180149101999875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d7dba738f3d72b12
  have hBridge2 : q11EdgeS003G030082E0AtanP3 = N3.frac (2365208313599636015698960353028499662519533126890077439846265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_288a1fee3c48745b
  have hBridge3 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge10 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2365208313599636015698960353028499662519533126890077439846265625 : Int) * (1332364744235570958025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3151320169813025146913286184338464607916340025236533148258164530180149101999875390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E0AtanP3 * (q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (3151320169813025146913286184338464607916340025236533148258164530180149101999875390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3151320169813025146913286184338464607916340025236533148258164530180149101999875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3151320169813025146913286184338464607916340025236533148258164530180149101999875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082E0AtanP3 * (q11EdgeS003G030082E0AtanDown ^ 2)) = q11EdgeS003G030082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E0AtanDown ^ 2) 3 q11EdgeS003G030082E0AtanP3 q11EdgeS003G030082E0AtanP4 q11EdgeS003G030082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_846ba42f7426ddb1 : q11EdgeS003G030082E0AtanP5 = N3.frac (4198707892057327289179042956176634404725123609685635246323126221128199810570505612657432214200152353515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanP5_exact : (q11EdgeS003G030082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G030082E0AtanP5 = N3.frac (4198707892057327289179042956176634404725123609685635246323126221128199810570505612657432214200152353515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_846ba42f7426ddb1
  have hBridge2 : q11EdgeS003G030082E0AtanP4 = N3.frac (3151320169813025146913286184338464607916340025236533148258164530180149101999875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d7dba738f3d72b12
  have hBridge3 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge10 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3151320169813025146913286184338464607916340025236533148258164530180149101999875390625 : Int) * (1332364744235570958025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4198707892057327289179042956176634404725123609685635246323126221128199810570505612657432214200152353515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E0AtanP4 * (q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (4198707892057327289179042956176634404725123609685635246323126221128199810570505612657432214200152353515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4198707892057327289179042956176634404725123609685635246323126221128199810570505612657432214200152353515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4198707892057327289179042956176634404725123609685635246323126221128199810570505612657432214200152353515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082E0AtanP4 * (q11EdgeS003G030082E0AtanDown ^ 2)) = q11EdgeS003G030082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E0AtanDown ^ 2) 4 q11EdgeS003G030082E0AtanP4 q11EdgeS003G030082E0AtanP5 q11EdgeS003G030082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bf82722aafa66c8d : q11EdgeS003G030082E0AtanP6 = N3.frac (5594210366720834147570322416204168082372339566428430280964880272950207034415788230278600360752490028088470102143634258056640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanP6_exact : (q11EdgeS003G030082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G030082E0AtanP6 = N3.frac (5594210366720834147570322416204168082372339566428430280964880272950207034415788230278600360752490028088470102143634258056640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bf82722aafa66c8d
  have hBridge2 : q11EdgeS003G030082E0AtanP5 = N3.frac (4198707892057327289179042956176634404725123609685635246323126221128199810570505612657432214200152353515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_846ba42f7426ddb1
  have hBridge3 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36501571805 : Int) * (-36501571805 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1332364744235570958025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082E0AtanDown ^ 2) = (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanDown) := pow_two q11EdgeS003G030082E0AtanDown
  have hBridge10 : (q11EdgeS003G030082E0AtanDown ^ 2) = N3.frac (1332364744235570958025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4198707892057327289179042956176634404725123609685635246323126221128199810570505612657432214200152353515625 : Int) * (1332364744235570958025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5594210366720834147570322416204168082372339566428430280964880272950207034415788230278600360752490028088470102143634258056640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082E0AtanP5 * (q11EdgeS003G030082E0AtanDown ^ 2)) = N3.frac (5594210366720834147570322416204168082372339566428430280964880272950207034415788230278600360752490028088470102143634258056640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5594210366720834147570322416204168082372339566428430280964880272950207034415788230278600360752490028088470102143634258056640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5594210366720834147570322416204168082372339566428430280964880272950207034415788230278600360752490028088470102143634258056640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082E0AtanP5 * (q11EdgeS003G030082E0AtanDown ^ 2)) = q11EdgeS003G030082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082E0AtanDown ^ 2) 5 q11EdgeS003G030082E0AtanP5 q11EdgeS003G030082E0AtanP6 q11EdgeS003G030082E0AtanP5_exact hBridge19
def q11EdgeS003G030082E0AtanSeries : QI := ⟨((-250258683008600687254311291255537860823119138575476063641472683108604561872037975966760943416454039594925516847252316734347436425907406740818855098335687345 : Rat) / (9009 * 2 ^ 507)), ((-250258683005167319191474732603966757513635266169153478110462083570141507123503747376389570015312203455219763290252311051034890709813878445206521746001169743 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G030082E0AtanShifted : QI := ⟨((321610652576923039622872542485928630085698375899740372414102012553836029178848907036237806744663359549240895999884511384884738757710049071304860853912171835644167634939547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((321610652578560197096620746003901770272419592033275216224261910337029788736944219825094770455603302235479785171490388185691863982416535104563859318484753731253290767880549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G030082E0AtanPositive : QI := ⟨((2505705384831168432050470150952323627301974062011149412424149018211873672467242993628104197769480602975296194564575663378056819545382792948061112846873515817511958222859931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2505705384832805589533217980931031735172700657166510379513825434608593424056727152832725953158829271572467511794581219912681186633280559706332940371572404325064879178387813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G030082E0AtanValue : QI := ⟨((765324043843 : Rat) / 549755813888), ((191331010961 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_278a87557dffb111 : q11EdgeS003G030082E0AtanSeries.lo = N3.frac (-250258683008600687254311291255537860823119138575476063641472683108604561872037975966760943416454039594925516847252316734347436425907406740818855098335687345) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b722b0c63c05ecc1 : q11EdgeS003G030082E0AtanSeries.hi = N3.frac (-250258683005167319191474732603966757513635266169153478110462083570141507123503747376389570015312203455219763290252311051034890709813878445206521746001169743) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanSeries_exact : atser q11EdgeS003G030082E0AtanRatio = q11EdgeS003G030082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082E0AtanRatio q11EdgeS003G030082E0AtanDown q11EdgeS003G030082E0AtanUp q11EdgeS003G030082E0AtanH0 q11EdgeS003G030082E0AtanP6 q11EdgeS003G030082E0AtanSeries
    q11EdgeS003G030082E0AtanDown_exact q11EdgeS003G030082E0AtanUp_exact q11EdgeS003G030082E0AtanH0_exact q11EdgeS003G030082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082E0AtanDown = N3.frac (-36501571805) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G030082E0AtanUp = N3.frac (-73003143609) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082E0AtanH0 = N3.frac (1744996557439391264077048744923975408859005836897191942146151044927854526710023461364817142756719486597722352742963580457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af8fe17b1b703bdb
  have hBridge7 : q11EdgeS003G030082E0AtanP6 = N3.frac (5594210366720834147570322416204168082372339566428430280964880272950207034415788230278600360752490028088470102143634258056640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bf82722aafa66c8d
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-36501571805 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36501571804 rfl
  have hBridge11 : q11EdgeS003G030082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-36501571805 : Int) * (1744996557439391264077048744923975408859005836897191942146151044927854526710023461364817142756719486597722352742963580457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-63695117140851747161198111815327617652521234676416970079115138170809863051300211788242516237029331986289497608100823840551080214885 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanH0) = N3.frac (-63695117140851747161198111815327617652521234676416970079115138170809863051300211788242516237029331986289497608100823840551080214885) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G030082E0AtanDown) = N3.frac (36501571805) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-36501571805) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (36501571805 : Int) * (5594210366720834147570322416204168082372339566428430280964880272950207034415788230278600360752490028088470102143634258056640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (204197471393135910027034089962077536799003107429829915294075901966319981256344000313188206222905918592817758325991550294112367530517578125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G030082E0AtanDown) * q11EdgeS003G030082E0AtanP6) = N3.frac (204197471393135910027034089962077536799003107429829915294075901966319981256344000313188206222905918592817758325991550294112367530517578125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (204197471393135910027034089962077536799003107429829915294075901966319981256344000313188206222905918592817758325991550294112367530517578125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (204197471393135910027034089962077536799003107429829915294075901966319981256344000313188206222905918592817758325991550294112367530517578125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G030082E0AtanDown) * q11EdgeS003G030082E0AtanP6) / (13 : Rat)) = N3.frac (204197471393135910027034089962077536799003107429829915294075901966319981256344000313188206222905918592817758325991550294112367530517578125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-63695117140851747161198111815327617652521234676416970079115138170809863051300211788242516237029331986289497608100823840551080214885 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (204197471393135910027034089962077536799003107429829915294075901966319981256344000313188206222905918592817758325991550294112367530517578125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-250258683008600687254311291255537860823119138575476063641472683108604561872037975966760943416454039594925516847252316734347436425907406740818855098335687345 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanH0) - (((-q11EdgeS003G030082E0AtanDown) * q11EdgeS003G030082E0AtanP6) / (13 : Rat))) = N3.frac (-250258683008600687254311291255537860823119138575476063641472683108604561872037975966760943416454039594925516847252316734347436425907406740818855098335687345) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-63695117140851747161198111815327617652521234676416970079115138170809863051300211788242516237029331986289497608100823840551080214885 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (204197471393135910027034089962077536799003107429829915294075901966319981256344000313188206222905918592817758325991550294112367530517578125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-250258683008600404236615940369166563353870451136010060223165785364341964282837850647266922123669605516071691899649147088934396601618699101077457800972406095 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanH0) + (((-q11EdgeS003G030082E0AtanDown) * q11EdgeS003G030082E0AtanP6) / (13 : Rat))) = N3.frac (-250258683008600404236615940369166563353870451136010060223165785364341964282837850647266922123669605516071691899649147088934396601618699101077457800972406095) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-73003143609 : Int) * 549755813888 - (-36501571805 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G030082E0AtanUp - q11EdgeS003G030082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-250258683008600404236615940369166563353870451136010060223165785364341964282837850647266922123669605516071691899649147088934396601618699101077457800972406095 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-250258683005167319191474732603966757513635266169153478110462083570141507123503747376389570015312203455219763290252311051034890709813878445206521746001169743 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanH0) + (((-q11EdgeS003G030082E0AtanDown) * q11EdgeS003G030082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G030082E0AtanUp - q11EdgeS003G030082E0AtanDown)) = N3.frac (-250258683005167319191474732603966757513635266169153478110462083570141507123503747376389570015312203455219763290252311051034890709813878445206521746001169743) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G030082E0AtanSeries.lo = N3.frac (-250258683008600687254311291255537860823119138575476063641472683108604561872037975966760943416454039594925516847252316734347436425907406740818855098335687345) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_278a87557dffb111
  have hBridge53 : q11EdgeS003G030082E0AtanSeries.hi = N3.frac (-250258683005167319191474732603966757513635266169153478110462083570141507123503747376389570015312203455219763290252311051034890709813878445206521746001169743) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b722b0c63c05ecc1
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-250258683008600687254311291255537860823119138575476063641472683108604561872037975966760943416454039594925516847252316734347436425907406740818855098335687345 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-250258683008600687254311291255537860823119138575476063641472683108604561872037975966760943416454039594925516847252316734347436425907406740818855098335687345 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanH0) - (((-q11EdgeS003G030082E0AtanDown) * q11EdgeS003G030082E0AtanP6) / (13 : Rat))) = q11EdgeS003G030082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-250258683005167319191474732603966757513635266169153478110462083570141507123503747376389570015312203455219763290252311051034890709813878445206521746001169743 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-250258683005167319191474732603966757513635266169153478110462083570141507123503747376389570015312203455219763290252311051034890709813878445206521746001169743 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G030082E0AtanDown * q11EdgeS003G030082E0AtanH0) + (((-q11EdgeS003G030082E0AtanDown) * q11EdgeS003G030082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G030082E0AtanUp - q11EdgeS003G030082E0AtanDown)) = q11EdgeS003G030082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f64c56c47fc34c39 : q11EdgeS003G030082E0AtanShifted.lo = N3.frac (321610652576923039622872542485928630085698375899740372414102012553836029178848907036237806744663359549240895999884511384884738757710049071304860853912171835644167634939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef1857f2691bc8ac : q11EdgeS003G030082E0AtanShifted.hi = N3.frac (321610652578560197096620746003901770272419592033275216224261910337029788736944219825094770455603302235479785171490388185691863982416535104563859318484753731253290767880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanShifted_exact : atanS q11EdgeS003G030082E0AtanReduced = q11EdgeS003G030082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082E0AtanReduced q11EdgeS003G030082E0AtanRatio q11EdgeS003G030082E0AtanIndex q11EdgeS003G030082E0AtanSeries q11EdgeS003G030082E0AtanShifted
    q11EdgeS003G030082E0AtanIndex_exact q11EdgeS003G030082E0AtanRatio_exact q11EdgeS003G030082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G030082E0AtanSeries.lo = N3.frac (-250258683008600687254311291255537860823119138575476063641472683108604561872037975966760943416454039594925516847252316734347436425907406740818855098335687345) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_278a87557dffb111
  have hBridge9 : q11EdgeS003G030082E0AtanSeries.hi = N3.frac (-250258683005167319191474732603966757513635266169153478110462083570141507123503747376389570015312203455219763290252311051034890709813878445206521746001169743) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b722b0c63c05ecc1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-250258683008600687254311291255537860823119138575476063641472683108604561872037975966760943416454039594925516847252316734347436425907406740818855098335687345 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (321610652576923039622872542485928630085698375899740372414102012553836029178848907036237806744663359549240895999884511384884738757710049071304860853912171835644167634939547 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G030082E0AtanSeries.lo) = N3.frac (321610652576923039622872542485928630085698375899740372414102012553836029178848907036237806744663359549240895999884511384884738757710049071304860853912171835644167634939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-250258683005167319191474732603966757513635266169153478110462083570141507123503747376389570015312203455219763290252311051034890709813878445206521746001169743 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (321610652578560197096620746003901770272419592033275216224261910337029788736944219825094770455603302235479785171490388185691863982416535104563859318484753731253290767880549 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G030082E0AtanSeries.hi) = N3.frac (321610652578560197096620746003901770272419592033275216224261910337029788736944219825094770455603302235479785171490388185691863982416535104563859318484753731253290767880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G030082E0AtanShifted.lo = N3.frac (321610652576923039622872542485928630085698375899740372414102012553836029178848907036237806744663359549240895999884511384884738757710049071304860853912171835644167634939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f64c56c47fc34c39
  have hBridge21 : q11EdgeS003G030082E0AtanShifted.hi = N3.frac (321610652578560197096620746003901770272419592033275216224261910337029788736944219825094770455603302235479785171490388185691863982416535104563859318484753731253290767880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef1857f2691bc8ac
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (321610652576923039622872542485928630085698375899740372414102012553836029178848907036237806744663359549240895999884511384884738757710049071304860853912171835644167634939547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (321610652576923039622872542485928630085698375899740372414102012553836029178848907036237806744663359549240895999884511384884738757710049071304860853912171835644167634939547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G030082E0AtanSeries.lo) = q11EdgeS003G030082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (321610652578560197096620746003901770272419592033275216224261910337029788736944219825094770455603302235479785171490388185691863982416535104563859318484753731253290767880549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (321610652578560197096620746003901770272419592033275216224261910337029788736944219825094770455603302235479785171490388185691863982416535104563859318484753731253290767880549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G030082E0AtanSeries.hi) = q11EdgeS003G030082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G030082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8b954ad737a04882 : q11EdgeS003G030082E0AtanPositive.lo = N3.frac (2505705384831168432050470150952323627301974062011149412424149018211873672467242993628104197769480602975296194564575663378056819545382792948061112846873515817511958222859931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc63be40cc5331ce : q11EdgeS003G030082E0AtanPositive.hi = N3.frac (2505705384832805589533217980931031735172700657166510379513825434608593424056727152832725953158829271572467511794581219912681186633280559706332940371572404325064879178387813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082E0AtanPositive_exact : atanP q11EdgeS003G030082E0AtanMagnitude = q11EdgeS003G030082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082E0AtanMagnitude q11EdgeS003G030082E0AtanReduced q11EdgeS003G030082E0AtanShifted q11EdgeS003G030082E0AtanPositive
    q11EdgeS003G030082E0AtanReduced_exact q11EdgeS003G030082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082E0AtanMagnitude = N3.frac (732731371992277481) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (1 : Int) * 132335790234375000 < (732731371992277481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 600395581757902480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082E0AtanShifted.lo = N3.frac (321610652576923039622872542485928630085698375899740372414102012553836029178848907036237806744663359549240895999884511384884738757710049071304860853912171835644167634939547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f64c56c47fc34c39
  have hBridge24 : q11EdgeS003G030082E0AtanShifted.hi = N3.frac (321610652578560197096620746003901770272419592033275216224261910337029788736944219825094770455603302235479785171490388185691863982416535104563859318484753731253290767880549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef1857f2691bc8ac
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (321610652578560197096620746003901770272419592033275216224261910337029788736944219825094770455603302235479785171490388185691863982416535104563859318484753731253290767880549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2505705384831168432050470150952323627301974062011149412424149018211873672467242993628104197769480602975296194564575663378056819545382792948061112846873515817511958222859931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082E0AtanShifted.hi) = N3.frac (2505705384831168432050470150952323627301974062011149412424149018211873672467242993628104197769480602975296194564575663378056819545382792948061112846873515817511958222859931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (321610652576923039622872542485928630085698375899740372414102012553836029178848907036237806744663359549240895999884511384884738757710049071304860853912171835644167634939547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2505705384832805589533217980931031735172700657166510379513825434608593424056727152832725953158829271572467511794581219912681186633280559706332940371572404325064879178387813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082E0AtanShifted.lo) = N3.frac (2505705384832805589533217980931031735172700657166510379513825434608593424056727152832725953158829271572467511794581219912681186633280559706332940371572404325064879178387813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082E0AtanPositive.lo = N3.frac (2505705384831168432050470150952323627301974062011149412424149018211873672467242993628104197769480602975296194564575663378056819545382792948061112846873515817511958222859931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b954ad737a04882
  have hBridge46 : q11EdgeS003G030082E0AtanPositive.hi = N3.frac (2505705384832805589533217980931031735172700657166510379513825434608593424056727152832725953158829271572467511794581219912681186633280559706332940371572404325064879178387813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc63be40cc5331ce
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2505705384831168432050470150952323627301974062011149412424149018211873672467242993628104197769480602975296194564575663378056819545382792948061112846873515817511958222859931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2505705384831168432050470150952323627301974062011149412424149018211873672467242993628104197769480602975296194564575663378056819545382792948061112846873515817511958222859931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082E0AtanShifted.hi) = q11EdgeS003G030082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2505705384832805589533217980931031735172700657166510379513825434608593424056727152832725953158829271572467511794581219912681186633280559706332940371572404325064879178387813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2505705384832805589533217980931031735172700657166510379513825434608593424056727152832725953158829271572467511794581219912681186633280559706332940371572404325064879178387813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082E0AtanShifted.lo) = q11EdgeS003G030082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082E0AtanValue_exact : atanI q11EdgeS003G030082E0AtanArgument = q11EdgeS003G030082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082E0AtanArgument q11EdgeS003G030082E0AtanMagnitude q11EdgeS003G030082E0AtanPositive q11EdgeS003G030082E0AtanValue
    q11EdgeS003G030082E0AtanMagnitude_exact q11EdgeS003G030082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082E0AtanArgument = N3.frac (732731371992277481) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (0 : Int) * 132335790234375000 ≤ (732731371992277481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 732731371992277481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082E0AtanPositive.lo = N3.frac (2505705384831168432050470150952323627301974062011149412424149018211873672467242993628104197769480602975296194564575663378056819545382792948061112846873515817511958222859931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b954ad737a04882
  have hBridge10 : q11EdgeS003G030082E0AtanPositive.hi = N3.frac (2505705384832805589533217980931031735172700657166510379513825434608593424056727152832725953158829271572467511794581219912681186633280559706332940371572404325064879178387813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc63be40cc5331ce
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1530648087686 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2505705384831168432050470150952323627301974062011149412424149018211873672467242993628104197769480602975296194564575663378056819545382792948061112846873515817511958222859931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 345971345069739320534417346169041931652895414939594553742757320440895750080168719612303382983755019699496193506598798333341140569483119228210890264720551962030907857043456 rfl
  have hInt13 : (2505705384831168432050470150952323627301974062011149412424149018211873672467242993628104197769480602975296194564575663378056819545382792948061112846873515817511958222859931 : Int) * 1099511627776 < ((1530648087686 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1453953947077254216266658458196182724250408307765603852535011962712062585601576462574182228696180927063952179131657346669224671455778203160548674252655448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G030082E0AtanPositive.lo) = N3.frac (1530648087686) 1099511627776 := root129_rdn_cert (1530648087686 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1530648087688 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2505705384832805589533217980931031735172700657166510379513825434608593424056727152832725953158829271572467511794581219912681186633280559706332940371572404325064879178387813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 346119741704470960954384648315413294874684229858078104940698694332028625638823267951073032998028509637532675777974214859009726806861591203447072944795942237953751030693887 rfl
  have hInt17 : (2505705384832805589533217980931031735172700657166510379513825434608593424056727152832725953158829271572467511794581219912681186633280559706332940371572404325064879178387813 : Int) * 1099511627776 ≤ (1530648087688 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1453805550442522575846691156049811361028619492847120301337070588820929710042921914235412578681907437125915696860281930143556085218399731185312491572580057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G030082E0AtanPositive.hi) = N3.frac (1530648087688) 1099511627776 := root129_rup_cert (1530648087688 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082E0AtanValue.lo = N3.frac (765324043843) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G030082E0AtanValue.hi = N3.frac (191331010961) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1530648087686 : Int) * 549755813888 = (765324043843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082E0AtanPositive.lo) = q11EdgeS003G030082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1530648087688 : Int) * 137438953472 = (191331010961 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082E0AtanPositive.hi) = q11EdgeS003G030082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082E0 : EV := ⟨⟨((137794197373 : Rat) / 549755813888), ((275588395929 : Rat) / 1099511627776)⟩, ⟨((1883925852525 : Rat) / 2199023255552), ((235490731693 : Rat) / 274877906944)⟩, ⟨((765324043843 : Rat) / 549755813888), ((191331010961 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G030082E0AtU_exact : edge q11EdgeS003G030082E0U q11EdgeS003G030082Y = q11EdgeS003G030082E0 := by
  refine q11Edge082_exact q11EdgeS003G030082E0U q11EdgeS003G030082Y q11EdgeS003G030082E0LogArgument q11EdgeS003G030082E0AtanArgument q11EdgeS003G030082E0LogValue q11EdgeS003G030082E0AtanValue q11EdgeS003G030082E0
    q11EdgeS003G030082E0LogArgument_exact q11EdgeS003G030082E0AtanArgument_exact q11EdgeS003G030082E0LogValue_exact q11EdgeS003G030082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082E0U = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge5 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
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
  have hInt17 : 0 < (316118710728845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316118710728844999 rfl
  have hInt18 : (0 : Int) * 316118710728845000 ≤ (732731371992277481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 732731371992277481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082E0LogValue.lo = N3.frac (1883925852525) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G030082E0LogValue.hi = N3.frac (235490731693) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1883925852525 : Int) * (2199023255552 : Int) = (1883925852525 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.lo) = N3.frac (1883925852525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (235490731693 : Int) * (274877906944 : Int) = (235490731693 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.hi) = N3.frac (235490731693) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082E0AtanValue.lo = N3.frac (765324043843) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G030082E0AtanValue.hi = N3.frac (191331010961) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1883925852525 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-315097403027 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.lo) - (1 : Rat)) = N3.frac (-315097403027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (732731371992277481 : Int) * (-315097403027 : Int) * (695152396407845682612797440000 : Int) = (-230881752431177317362273334987 : Int) * 316118710728845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.lo) - (1 : Rat))) = N3.frac (-230881752431177317362273334987) (695152396407845682612797440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (765324043843 : Int) * (34757619820392284130639872 : Int) = (20255952425466172749140625 : Int) * 63223742145769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082E0AtanValue.lo) = N3.frac (20255952425466172749140625) (34757619820392284130639872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-230881752431177317362273334987 : Int) * 34757619820392284130639872 + (20255952425466172749140625 : Int) * 695152396407845682612797440000) * (695152396407845682612797440000 : Int) = (174237296078146137620539165013 : Int) * 695152396407845682612797440000 * 34757619820392284130639872 := rfl
  have hBridge57 : ((q11EdgeS003G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082E0AtanValue.lo)) = N3.frac (174237296078146137620539165013) (695152396407845682612797440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((235490731693 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-39387175251 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.hi) - (1 : Rat)) = N3.frac (-39387175251) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86894049550980710326599680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (732731371992277481 : Int) * (-39387175251 : Int) * (86894049550980710326599680000 : Int) = (-28860218960565506162767822731 : Int) * 316118710728845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.hi) - (1 : Rat))) = N3.frac (-28860218960565506162767822731) (86894049550980710326599680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8689404955098071032659968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (191331010961 : Int) * (8689404955098071032659968 : Int) = (5063988106373159976796875 : Int) * 63223742145769 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082E0AtanValue.hi) = N3.frac (5063988106373159976796875) (8689404955098071032659968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86894049550980710326599680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8689404955098071032659968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86894049550980710326599680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-28860218960565506162767822731 : Int) * 8689404955098071032659968 + (5063988106373159976796875 : Int) * 86894049550980710326599680000) * (86894049550980710326599680000 : Int) = (21779662103166093605200927269 : Int) * 86894049550980710326599680000 * 8689404955098071032659968 := rfl
  have hBridge77 : ((q11EdgeS003G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082E0AtanValue.hi)) = N3.frac (21779662103166093605200927269) (86894049550980710326599680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (695152396407845682612797440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (275588394746 : Int) * 695152396407845682612797440000 ≤ (174237296078146137620539165013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298072284218879168145247961088 rfl
  have hInt80 : (174237296078146137620539165013 : Int) * 1099511627776 < ((275588394746 : Int)+1) * 695152396407845682612797440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397080112188966514467549478911 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082E0AtanValue.lo))) = N3.frac (275588394746) 1099511627776 := root129_rdn_cert (275588394746 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86894049550980710326599680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((275588395929 : Int)-1) * 86894049550980710326599680000 < (21779662103166093605200927269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20488604968025039284673183743 rfl
  have hInt84 : (21779662103166093605200927269 : Int) * 1099511627776 ≤ (275588395929 : Int) * 86894049550980710326599680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66405444582955671041926496256 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082E0AtanValue.hi))) = N3.frac (275588395929) 1099511627776 := root129_rup_cert (275588395929 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082E0.g.lo = N3.frac (137794197373) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (275588394746 : Int) * 549755813888 = (137794197373 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082E0AtanValue.lo))) = q11EdgeS003G030082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082E0.g.hi = N3.frac (275588395929) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (275588395929 : Int) * 1099511627776 = (275588395929 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082E0AtanValue.hi))) = q11EdgeS003G030082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082E0.l.lo = N3.frac (1883925852525) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1883925852525 : Int) * 2199023255552 = (1883925852525 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.lo) = q11EdgeS003G030082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082E0.l.hi = N3.frac (235490731693) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (235490731693 : Int) * 274877906944 = (235490731693 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082E0LogValue.hi) = q11EdgeS003G030082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082E0.a.lo = N3.frac (765324043843) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (765324043843 : Int) * 549755813888 = (765324043843 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G030082E0AtanValue.lo = q11EdgeS003G030082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082E0.a.hi = N3.frac (191331010961) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (191331010961 : Int) * 137438953472 = (191331010961 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G030082E0AtanValue.hi = q11EdgeS003G030082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082E0_exact : edge (q11EdgeS003G030082X) q11EdgeS003G030082Y = q11EdgeS003G030082E0 := by
  rw [q11EdgeS003G030082E0U_exact]
  exact q11EdgeS003G030082E0AtU_exact

end Li2Lean.P0.Q11Data
end
