/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G038.Coordinates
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
def q11EdgeS004G038082P07U : Rat := ((18900407113468884107 : Rat) / 35300025789312355625)
def q11EdgeS004G038082P07LogArgument : Rat := ((1707584520098188299118013258487797187449 : Rat) / 1246091820726117395756775992286469140625)
def q11EdgeS004G038082P07AtanArgument : Rat := ((18900407113468884107 : Rat) / 36747232971250000000)
theorem q11EdgeS004G038082P07U_exact : q11EdgeS004G038082X - pinnedEdge 7 = q11EdgeS004G038082P07U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35300025789312355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 32 - (36 : Int) * 282400206314498845000) * (35300025789312355625 : Int) = (18900407113468884107 : Int) * 282400206314498845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G038082X - pinnedEdge 7) = N3.frac (18900407113468884107) (35300025789312355625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082P07U = N3.frac (18900407113468884107) (35300025789312355625) := rfl
  have hInt9 : (35300025789312355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35300025789312355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (18900407113468884107 : Int) * 35300025789312355625 = (18900407113468884107 : Int) * 35300025789312355625 := rfl
  have hBridge12 : (q11EdgeS004G038082X - pinnedEdge 7) = q11EdgeS004G038082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082P07LogArgument_exact : q11EdgeS004G038082P07U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082P07LogArgument := by
  have hBridge1 : q11EdgeS004G038082P07U = N3.frac (18900407113468884107) (35300025789312355625) := rfl
  have hInt2 : (35300025789312355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35300025789312355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246091820726117395756775992286469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18900407113468884107 : Int) * (18900407113468884107 : Int) * (1246091820726117395756775992286469140625 : Int) = (357225389054865195791450758487797187449 : Int) * 35300025789312355625 * 35300025789312355625 := rfl
  have hBridge6 : (q11EdgeS004G038082P07U * q11EdgeS004G038082P07U) = N3.frac (357225389054865195791450758487797187449) (1246091820726117395756775992286469140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07U ^ 2) = (q11EdgeS004G038082P07U * q11EdgeS004G038082P07U) := pow_two q11EdgeS004G038082P07U
  have hBridge8 : (q11EdgeS004G038082P07U ^ 2) = N3.frac (357225389054865195791450758487797187449) (1246091820726117395756775992286469140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt10 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58795572754000000 : Int) * (58795572754000000 : Int) * (3189995061058860533137346540253361 : Int) = (3456919375470907144516000000000000 : Int) * 56480041262899769 * 56480041262899769 := rfl
  have hBridge14 : (q11EdgeS004G038082Y * q11EdgeS004G038082Y) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G038082Y ^ 2) = (q11EdgeS004G038082Y * q11EdgeS004G038082Y) := pow_two q11EdgeS004G038082Y
  have hBridge16 : (q11EdgeS004G038082Y ^ 2) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := hBridge15.trans hBridge14
  have hInt17 : (1246091820726117395756775992286469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1246091820726117395756775992286469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((357225389054865195791450758487797187449 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 1246091820726117395756775992286469140625) * (1246091820726117395756775992286469140625 : Int) = (1707584520098188299118013258487797187449 : Int) * 1246091820726117395756775992286469140625 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082P07U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (1707584520098188299118013258487797187449) (1246091820726117395756775992286469140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082P07LogArgument = N3.frac (1707584520098188299118013258487797187449) (1246091820726117395756775992286469140625) := rfl
  have hInt23 : (1246091820726117395756775992286469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1246091820726117395756775992286469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1707584520098188299118013258487797187449 : Int) * 1246091820726117395756775992286469140625 = (1707584520098188299118013258487797187449 : Int) * 1246091820726117395756775992286469140625 := rfl
  have hBridge26 : ((q11EdgeS004G038082P07U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082P07AtanArgument_exact : q11EdgeS004G038082P07U / q11EdgeS004G038082Y = q11EdgeS004G038082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G038082P07U = N3.frac (18900407113468884107) (35300025789312355625) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (35300025789312355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36747232971250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18900407113468884107 : Int) * 56480041262899769 * (36747232971250000000 : Int) = (18900407113468884107 : Int) * 35300025789312355625 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082P07U / q11EdgeS004G038082Y) = N3.frac (18900407113468884107) (36747232971250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082P07AtanArgument = N3.frac (18900407113468884107) (36747232971250000000) := rfl
  have hInt10 : (36747232971250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36747232971250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18900407113468884107 : Int) * 36747232971250000000 = (18900407113468884107 : Int) * 36747232971250000000 := rfl
  have hBridge13 : (q11EdgeS004G038082P07U / q11EdgeS004G038082Y) = q11EdgeS004G038082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082P07LogK : Int := 1
def q11EdgeS004G038082P07LogDown : Rat := ((753359023801 : Rat) / 1099511627776)
def q11EdgeS004G038082P07LogUp : Rat := ((376679511901 : Rat) / 549755813888)
def q11EdgeS004G038082P07LogY : Rat := ((-346152603975 : Rat) / 1852870651577)
theorem q11EdgeS004G038082P07LogK_exact : logRed q11EdgeS004G038082P07LogArgument = q11EdgeS004G038082P07LogK := by
  have hBridge1 : q11EdgeS004G038082P07LogArgument = N3.frac (1707584520098188299118013258487797187449) (1246091820726117395756775992286469140625) := rfl
  have hInt2 : (1246091820726117395756775992286469140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (569714614073491082170857133432684575674 : Int) * 1707584520098188299118013258487797187449 + (-780709607177037721350156076655482248921 : Int) * 1246091820726117395756775992286469140625 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082P07LogArgument.num = (1707584520098188299118013258487797187449 : Int) ∧ q11EdgeS004G038082P07LogArgument.den = (1246091820726117395756775992286469140625 : Nat) := N3.canonical hInt2 (569714614073491082170857133432684575674) (-780709607177037721350156076655482248921) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1707584520098188299118013258487797187449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1707584520098188299118013258487797187449 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1707584520098188299118013258487797187449 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 129 ≤ 1246091820726117395756775992286469140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1246091820726117395756775992286469140625 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1246091820726117395756775992286469140625 = 129 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1246091820726117395756775992286469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2492183641452234791513551984572938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1707584520098188299118013258487797187449 : Int) * 1 * (2492183641452234791513551984572938281250 : Int) = (1707584520098188299118013258487797187449 : Int) * 1246091820726117395756775992286469140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082P07LogArgument / pow2z (1 : Int)) = N3.frac (1707584520098188299118013258487797187449) (2492183641452234791513551984572938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2492183641452234791513551984572938281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2492183641452234791513551984572938281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1707584520098188299118013258487797187449 : Int) * 3 ≤ (4 : Int) * 2492183641452234791513551984572938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4845981005514374268700168162828361562653 rfl
  have hBridge42 : (q11EdgeS004G038082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2492183641452234791513551984572938281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2492183641452234791513551984572938281249 rfl
  have hInt45 : (2 : Int) * 2492183641452234791513551984572938281250 ≤ (1707584520098188299118013258487797187449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138386277390095314326935806317514999847 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G038082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 129 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G038082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1707584520098188299118013258487797187449 : Int) - (Nat.log2 1246091820726117395756775992286469140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G038082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G038082P07LogDown_exact : rdn (q11EdgeS004G038082P07LogArgument / pow2z q11EdgeS004G038082P07LogK) = q11EdgeS004G038082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G038082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P07LogArgument = N3.frac (1707584520098188299118013258487797187449) (1246091820726117395756775992286469140625) := rfl
  have hInt10 : (1246091820726117395756775992286469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2492183641452234791513551984572938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1707584520098188299118013258487797187449 : Int) * 1 * (2492183641452234791513551984572938281250 : Int) = (1707584520098188299118013258487797187449 : Int) * 1246091820726117395756775992286469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P07LogArgument / pow2z q11EdgeS004G038082P07LogK) = N3.frac (1707584520098188299118013258487797187449) (2492183641452234791513551984572938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2492183641452234791513551984572938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753359023801 : Int) * 2492183641452234791513551984572938281250 ≤ (1707584520098188299118013258487797187449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981803607305260603132738359881804952174 rfl
  have hInt18 : (1707584520098188299118013258487797187449 : Int) * 1099511627776 < ((753359023801 : Int)+1) * 2492183641452234791513551984572938281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1510380034146974188380813624691133329075 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082P07LogArgument / pow2z q11EdgeS004G038082P07LogK)) = N3.frac (753359023801) 1099511627776 := root129_rdn_cert (753359023801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P07LogDown = N3.frac (753359023801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753359023801 : Int) * 1099511627776 = (753359023801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082P07LogArgument / pow2z q11EdgeS004G038082P07LogK)) = q11EdgeS004G038082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P07LogUp_exact : rup (q11EdgeS004G038082P07LogArgument / pow2z q11EdgeS004G038082P07LogK) = q11EdgeS004G038082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G038082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P07LogArgument = N3.frac (1707584520098188299118013258487797187449) (1246091820726117395756775992286469140625) := rfl
  have hInt10 : (1246091820726117395756775992286469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2492183641452234791513551984572938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1707584520098188299118013258487797187449 : Int) * 1 * (2492183641452234791513551984572938281250 : Int) = (1707584520098188299118013258487797187449 : Int) * 1246091820726117395756775992286469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P07LogArgument / pow2z q11EdgeS004G038082P07LogK) = N3.frac (1707584520098188299118013258487797187449) (2492183641452234791513551984572938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2492183641452234791513551984572938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753359023802 : Int)-1) * 2492183641452234791513551984572938281250 < (1707584520098188299118013258487797187449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981803607305260603132738359881804952173 rfl
  have hInt18 : (1707584520098188299118013258487797187449 : Int) * 1099511627776 ≤ (753359023802 : Int) * 2492183641452234791513551984572938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1510380034146974188380813624691133329076 rfl
  have hBridge19 : (rup (q11EdgeS004G038082P07LogArgument / pow2z q11EdgeS004G038082P07LogK)) = N3.frac (753359023802) 1099511627776 := root129_rup_cert (753359023802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P07LogUp = N3.frac (376679511901) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753359023802 : Int) * 549755813888 = (376679511901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082P07LogArgument / pow2z q11EdgeS004G038082P07LogK)) = q11EdgeS004G038082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P07LogY_exact : logCoordinate q11EdgeS004G038082P07LogDown = q11EdgeS004G038082P07LogY := by
  have hBridge1 : q11EdgeS004G038082P07LogDown = N3.frac (753359023801) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753359023801 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346152603975 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082P07LogDown - (1 : Rat)) = N3.frac (-346152603975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753359023801 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852870651577 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082P07LogDown + (1 : Rat)) = N3.frac (1852870651577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346152603975 : Int) * 1099511627776 * (1852870651577 : Int) = (-346152603975 : Int) * 1099511627776 * (1852870651577 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082P07LogDown - (1 : Rat)) / (q11EdgeS004G038082P07LogDown + (1 : Rat))) = N3.frac (-346152603975) (1852870651577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082P07LogDown = ((q11EdgeS004G038082P07LogDown - (1 : Rat)) / (q11EdgeS004G038082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082P07LogDown = N3.frac (-346152603975) (1852870651577) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt23 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346152603975 : Int) * 1852870651577 = (-346152603975 : Int) * 1852870651577 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082P07LogDown = q11EdgeS004G038082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082P07LogH0 : Rat := ((37159713742941700585540930337465025611082336342783968903450417958171721734491456632593772513724950681090413820762884979184348 : Rat) / 36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973)
def q11EdgeS004G038082P07LogH1 : Rat := ((10926482625707262732698562961073447580849930577600120834290504341000363968078233677451799065685131437 : Rat) / 32090227724177431934210332193337810498901259181807930662912472407165650543453482991297980024784630311)
def q11EdgeS004G038082P07LogH2 : Rat := ((3195584137724609949372383705571797078771579487262744842335192876176864389728 : Rat) / 15578704652370060644658231241409685175504051100024791586468440347324599589265)
def q11EdgeS004G038082P07LogH3 : Rat := ((133270112288258165554856173348930126984138797268951 : Rat) / 907551198695636906184118746755040576847260507130157)
def q11EdgeS004G038082P07LogH4 : Rat := ((38842820793377200530661844 : Rat) / 339879835496062276726105971)
def q11EdgeS004G038082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P07LogP1 : Rat := ((119821625238673185800625 : Rat) / 3433129651475376532586929)
def q11EdgeS004G038082P07LogP2 : Rat := ((14357221874837042990080516651469663122250390625 : Rat) / 11786379203839440340053490217597929569444941651041)
def q11EdgeS004G038082P07LogP3 : Rat := ((1720305658955204985380085555984501533095628533919709760214609619140625 : Rat) / 40464167928233923752359042185479701754555976883181276847969974928115843089)
def q11EdgeS004G038082P07LogP4 : Rat := ((206129819963299295730025358346645895149757281132035354699460131021535579119376757965087890625 : Rat) / 138918734736698839542036070101029482679226230224276756116504209554829656032266160135489091016383681)
def q11EdgeS004G038082P07LogP5 : Rat := ((24698810038157622794877112856560975507635398169674307826538406366773976193082259784966593393462428131198883056640625 : Rat) / 476926027370003170319550554705552371028346466414048678460552050899181293670783852030239958246911941346988637156329349505649)
def q11EdgeS004G038082P07LogP6 : Rat := ((2959451560233302046710753489063396956138417968110864600225978097003045511170964796622380390580808719282478101579338538627684116363525390625 : Rat) / 1637348886124314873179663058606891284557854870153753925453947579802532020487820314523709704115111490991818076622295257907014655733837564805269061921)
theorem q11EdgeS004G038082P07LogH6_exact : hsum (q11EdgeS004G038082P07LogY ^ 2) 6 0 = q11EdgeS004G038082P07LogH6 := by
  have hBridge1 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt2 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge6 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge8 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082P07LogH5_exact : hsum (q11EdgeS004G038082P07LogY ^ 2) 5 1 = q11EdgeS004G038082P07LogH5 := by
  have hBridge1 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt2 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge6 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge8 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119821625238673185800625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3433129651475376532586929 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH6)) = q11EdgeS004G038082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P07LogY ^ 2) 5 0 q11EdgeS004G038082P07LogH6 q11EdgeS004G038082P07LogH5 q11EdgeS004G038082P07LogH6_exact hBridge32
theorem q11EdgeS004G038082P07LogH4_exact : hsum (q11EdgeS004G038082P07LogY ^ 2) 4 2 = q11EdgeS004G038082P07LogH4 := by
  have hBridge1 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt2 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge6 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge8 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P07LogH4 = N3.frac (38842820793377200530661844) (339879835496062276726105971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37764426166229141858456219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119821625238673185800625 : Int) * (1 : Int) * (37764426166229141858456219 : Int) = (119821625238673185800625 : Int) * 3433129651475376532586929 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH5) = N3.frac (119821625238673185800625) (37764426166229141858456219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37764426166229141858456219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339879835496062276726105971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37764426166229141858456219 + (119821625238673185800625 : Int) * 9) * (339879835496062276726105971 : Int) = (38842820793377200530661844 : Int) * 9 * 37764426166229141858456219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH5)) = N3.frac (38842820793377200530661844) (339879835496062276726105971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339879835496062276726105971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339879835496062276726105971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38842820793377200530661844 : Int) * 339879835496062276726105971 = (38842820793377200530661844 : Int) * 339879835496062276726105971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH5)) = q11EdgeS004G038082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P07LogY ^ 2) 4 1 q11EdgeS004G038082P07LogH5 q11EdgeS004G038082P07LogH4 q11EdgeS004G038082P07LogH5_exact hBridge32
theorem q11EdgeS004G038082P07LogH3_exact : hsum (q11EdgeS004G038082P07LogY ^ 2) 3 3 = q11EdgeS004G038082P07LogH3 := by
  have hBridge1 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt2 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge6 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge8 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P07LogH3 = N3.frac (133270112288258165554856173348930126984138797268951) (907551198695636906184118746755040576847260507130157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P07LogH4 = N3.frac (38842820793377200530661844) (339879835496062276726105971) := rfl
  have hInt19 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339879835496062276726105971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129650171242233843740588392393577225263894358161451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119821625238673185800625 : Int) * (38842820793377200530661844 : Int) * (129650171242233843740588392393577225263894358161451 : Int) = (517134435146331687752540136478985960034919872500 : Int) * 3433129651475376532586929 * 339879835496062276726105971 := rfl
  have hBridge23 : ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH4) = N3.frac (517134435146331687752540136478985960034919872500) (129650171242233843740588392393577225263894358161451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129650171242233843740588392393577225263894358161451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (907551198695636906184118746755040576847260507130157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129650171242233843740588392393577225263894358161451 + (517134435146331687752540136478985960034919872500 : Int) * 7) * (907551198695636906184118746755040576847260507130157 : Int) = (133270112288258165554856173348930126984138797268951 : Int) * 7 * 129650171242233843740588392393577225263894358161451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH4)) = N3.frac (133270112288258165554856173348930126984138797268951) (907551198695636906184118746755040576847260507130157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (907551198695636906184118746755040576847260507130157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (907551198695636906184118746755040576847260507130157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133270112288258165554856173348930126984138797268951 : Int) * 907551198695636906184118746755040576847260507130157 = (133270112288258165554856173348930126984138797268951 : Int) * 907551198695636906184118746755040576847260507130157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH4)) = q11EdgeS004G038082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P07LogY ^ 2) 3 2 q11EdgeS004G038082P07LogH4 q11EdgeS004G038082P07LogH3 q11EdgeS004G038082P07LogH4_exact hBridge32
theorem q11EdgeS004G038082P07LogH2_exact : hsum (q11EdgeS004G038082P07LogY ^ 2) 2 4 = q11EdgeS004G038082P07LogH2 := by
  have hBridge1 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt2 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge6 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge8 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P07LogH2 = N3.frac (3195584137724609949372383705571797078771579487262744842335192876176864389728) (15578704652370060644658231241409685175504051100024791586468440347324599589265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P07LogH3 = N3.frac (133270112288258165554856173348930126984138797268951) (907551198695636906184118746755040576847260507130157) := rfl
  have hInt19 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (907551198695636906184118746755040576847260507130157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3115740930474012128931646248281937035100810220004958317293688069464919917853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119821625238673185800625 : Int) * (133270112288258165554856173348930126984138797268951 : Int) * (3115740930474012128931646248281937035100810220004958317293688069464919917853 : Int) = (15968641450119564088147491457972008734153853451557305008300961342388894375 : Int) * 3433129651475376532586929 * 907551198695636906184118746755040576847260507130157 := rfl
  have hBridge23 : ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH3) = N3.frac (15968641450119564088147491457972008734153853451557305008300961342388894375) (3115740930474012128931646248281937035100810220004958317293688069464919917853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3115740930474012128931646248281937035100810220004958317293688069464919917853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15578704652370060644658231241409685175504051100024791586468440347324599589265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3115740930474012128931646248281937035100810220004958317293688069464919917853 + (15968641450119564088147491457972008734153853451557305008300961342388894375 : Int) * 5) * (15578704652370060644658231241409685175504051100024791586468440347324599589265 : Int) = (3195584137724609949372383705571797078771579487262744842335192876176864389728 : Int) * 5 * 3115740930474012128931646248281937035100810220004958317293688069464919917853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH3)) = N3.frac (3195584137724609949372383705571797078771579487262744842335192876176864389728) (15578704652370060644658231241409685175504051100024791586468440347324599589265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15578704652370060644658231241409685175504051100024791586468440347324599589265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15578704652370060644658231241409685175504051100024791586468440347324599589265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3195584137724609949372383705571797078771579487262744842335192876176864389728 : Int) * 15578704652370060644658231241409685175504051100024791586468440347324599589265 = (3195584137724609949372383705571797078771579487262744842335192876176864389728 : Int) * 15578704652370060644658231241409685175504051100024791586468440347324599589265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH3)) = q11EdgeS004G038082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P07LogY ^ 2) 2 3 q11EdgeS004G038082P07LogH3 q11EdgeS004G038082P07LogH2 q11EdgeS004G038082P07LogH3_exact hBridge32
theorem q11EdgeS004G038082P07LogH1_exact : hsum (q11EdgeS004G038082P07LogY ^ 2) 1 5 = q11EdgeS004G038082P07LogH1 := by
  have hBridge1 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt2 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge6 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge8 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P07LogH1 = N3.frac (10926482625707262732698562961073447580849930577600120834290504341000363968078233677451799065685131437) (32090227724177431934210332193337810498901259181807930662912472407165650543453482991297980024784630311) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P07LogH2 = N3.frac (3195584137724609949372383705571797078771579487262744842335192876176864389728) (15578704652370060644658231241409685175504051100024791586468440347324599589265) := rfl
  have hInt19 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15578704652370060644658231241409685175504051100024791586468440347324599589265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10696742574725810644736777397779270166300419727269310220970824135721883514484494330432660008261543437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119821625238673185800625 : Int) * (3195584137724609949372383705571797078771579487262744842335192876176864389728 : Int) * (10696742574725810644736777397779270166300419727269310220970824135721883514484494330432660008261543437 : Int) = (76580016993817362653928521098059138183170283443603537773226735092826817864579782339713019141196000 : Int) * 3433129651475376532586929 * 15578704652370060644658231241409685175504051100024791586468440347324599589265 := rfl
  have hBridge23 : ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH2) = N3.frac (76580016993817362653928521098059138183170283443603537773226735092826817864579782339713019141196000) (10696742574725810644736777397779270166300419727269310220970824135721883514484494330432660008261543437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10696742574725810644736777397779270166300419727269310220970824135721883514484494330432660008261543437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32090227724177431934210332193337810498901259181807930662912472407165650543453482991297980024784630311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10696742574725810644736777397779270166300419727269310220970824135721883514484494330432660008261543437 + (76580016993817362653928521098059138183170283443603537773226735092826817864579782339713019141196000 : Int) * 3) * (32090227724177431934210332193337810498901259181807930662912472407165650543453482991297980024784630311 : Int) = (10926482625707262732698562961073447580849930577600120834290504341000363968078233677451799065685131437 : Int) * 3 * 10696742574725810644736777397779270166300419727269310220970824135721883514484494330432660008261543437 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH2)) = N3.frac (10926482625707262732698562961073447580849930577600120834290504341000363968078233677451799065685131437) (32090227724177431934210332193337810498901259181807930662912472407165650543453482991297980024784630311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32090227724177431934210332193337810498901259181807930662912472407165650543453482991297980024784630311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32090227724177431934210332193337810498901259181807930662912472407165650543453482991297980024784630311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10926482625707262732698562961073447580849930577600120834290504341000363968078233677451799065685131437 : Int) * 32090227724177431934210332193337810498901259181807930662912472407165650543453482991297980024784630311 = (10926482625707262732698562961073447580849930577600120834290504341000363968078233677451799065685131437 : Int) * 32090227724177431934210332193337810498901259181807930662912472407165650543453482991297980024784630311 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH2)) = q11EdgeS004G038082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P07LogY ^ 2) 1 4 q11EdgeS004G038082P07LogH2 q11EdgeS004G038082P07LogH1 q11EdgeS004G038082P07LogH2_exact hBridge32
theorem q11EdgeS004G038082P07LogH0_exact : hsum (q11EdgeS004G038082P07LogY ^ 2) 0 6 = q11EdgeS004G038082P07LogH0 := by
  have hBridge1 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt2 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge6 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge8 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P07LogH0 = N3.frac (37159713742941700585540930337465025611082336342783968903450417958171721734491456632593772513724950681090413820762884979184348) (36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P07LogH1 = N3.frac (10926482625707262732698562961073447580849930577600120834290504341000363968078233677451799065685131437) (32090227724177431934210332193337810498901259181807930662912472407165650543453482991297980024784630311) := rfl
  have hInt19 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32090227724177431934210332193337810498901259181807930662912472407165650543453482991297980024784630311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119821625238673185800625 : Int) * (10926482625707262732698562961073447580849930577600120834290504341000363968078233677451799065685131437 : Int) * (36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 : Int) = (436409635451456470935537625137493041899658428902220661987910038934762121841100026265295728712731197372288759725525067249375 : Int) * 3433129651475376532586929 * 32090227724177431934210332193337810498901259181807930662912472407165650543453482991297980024784630311 := rfl
  have hBridge23 : ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH1) = N3.frac (436409635451456470935537625137493041899658428902220661987910038934762121841100026265295728712731197372288759725525067249375) (36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 + (436409635451456470935537625137493041899658428902220661987910038934762121841100026265295728712731197372288759725525067249375 : Int) * 1) * (36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 : Int) = (37159713742941700585540930337465025611082336342783968903450417958171721734491456632593772513724950681090413820762884979184348 : Int) * 1 * 36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH1)) = N3.frac (37159713742941700585540930337465025611082336342783968903450417958171721734491456632593772513724950681090413820762884979184348) (36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37159713742941700585540930337465025611082336342783968903450417958171721734491456632593772513724950681090413820762884979184348 : Int) * 36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 = (37159713742941700585540930337465025611082336342783968903450417958171721734491456632593772513724950681090413820762884979184348 : Int) * 36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P07LogY ^ 2) * q11EdgeS004G038082P07LogH1)) = q11EdgeS004G038082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P07LogY ^ 2) 0 5 q11EdgeS004G038082P07LogH1 q11EdgeS004G038082P07LogH0 q11EdgeS004G038082P07LogH1_exact hBridge32
theorem q11EdgeS004G038082P07LogP0_exact : (q11EdgeS004G038082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P07LogP0 := by
  have hBridge1 : q11EdgeS004G038082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082P07LogP1_exact : (q11EdgeS004G038082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P07LogP1 := by
  have hBridge1 : q11EdgeS004G038082P07LogP1 = N3.frac (119821625238673185800625) (3433129651475376532586929) := rfl
  have hBridge2 : q11EdgeS004G038082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt4 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge8 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge10 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119821625238673185800625 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1 * 3433129651475376532586929 := rfl
  have hBridge15 : (q11EdgeS004G038082P07LogP0 * (q11EdgeS004G038082P07LogY ^ 2)) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119821625238673185800625 : Int) * 3433129651475376532586929 = (119821625238673185800625 : Int) * 3433129651475376532586929 := rfl
  have hBridge19 : (q11EdgeS004G038082P07LogP0 * (q11EdgeS004G038082P07LogY ^ 2)) = q11EdgeS004G038082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P07LogY ^ 2) 0 q11EdgeS004G038082P07LogP0 q11EdgeS004G038082P07LogP1 q11EdgeS004G038082P07LogP0_exact hBridge19
theorem q11EdgeS004G038082P07LogP2_exact : (q11EdgeS004G038082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P07LogP2 := by
  have hBridge1 : q11EdgeS004G038082P07LogP2 = N3.frac (14357221874837042990080516651469663122250390625) (11786379203839440340053490217597929569444941651041) := rfl
  have hBridge2 : q11EdgeS004G038082P07LogP1 = N3.frac (119821625238673185800625) (3433129651475376532586929) := rfl
  have hBridge3 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt4 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge8 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge10 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge9.trans hBridge8
  have hInt11 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11786379203839440340053490217597929569444941651041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119821625238673185800625 : Int) * (119821625238673185800625 : Int) * (11786379203839440340053490217597929569444941651041 : Int) = (14357221874837042990080516651469663122250390625 : Int) * 3433129651475376532586929 * 3433129651475376532586929 := rfl
  have hBridge15 : (q11EdgeS004G038082P07LogP1 * (q11EdgeS004G038082P07LogY ^ 2)) = N3.frac (14357221874837042990080516651469663122250390625) (11786379203839440340053490217597929569444941651041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11786379203839440340053490217597929569444941651041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11786379203839440340053490217597929569444941651041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14357221874837042990080516651469663122250390625 : Int) * 11786379203839440340053490217597929569444941651041 = (14357221874837042990080516651469663122250390625 : Int) * 11786379203839440340053490217597929569444941651041 := rfl
  have hBridge19 : (q11EdgeS004G038082P07LogP1 * (q11EdgeS004G038082P07LogY ^ 2)) = q11EdgeS004G038082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P07LogY ^ 2) 1 q11EdgeS004G038082P07LogP1 q11EdgeS004G038082P07LogP2 q11EdgeS004G038082P07LogP1_exact hBridge19
theorem q11EdgeS004G038082P07LogP3_exact : (q11EdgeS004G038082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P07LogP3 := by
  have hBridge1 : q11EdgeS004G038082P07LogP3 = N3.frac (1720305658955204985380085555984501533095628533919709760214609619140625) (40464167928233923752359042185479701754555976883181276847969974928115843089) := rfl
  have hBridge2 : q11EdgeS004G038082P07LogP2 = N3.frac (14357221874837042990080516651469663122250390625) (11786379203839440340053490217597929569444941651041) := rfl
  have hBridge3 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt4 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge8 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge10 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge9.trans hBridge8
  have hInt11 : (11786379203839440340053490217597929569444941651041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40464167928233923752359042185479701754555976883181276847969974928115843089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14357221874837042990080516651469663122250390625 : Int) * (119821625238673185800625 : Int) * (40464167928233923752359042185479701754555976883181276847969974928115843089 : Int) = (1720305658955204985380085555984501533095628533919709760214609619140625 : Int) * 11786379203839440340053490217597929569444941651041 * 3433129651475376532586929 := rfl
  have hBridge15 : (q11EdgeS004G038082P07LogP2 * (q11EdgeS004G038082P07LogY ^ 2)) = N3.frac (1720305658955204985380085555984501533095628533919709760214609619140625) (40464167928233923752359042185479701754555976883181276847969974928115843089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40464167928233923752359042185479701754555976883181276847969974928115843089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40464167928233923752359042185479701754555976883181276847969974928115843089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1720305658955204985380085555984501533095628533919709760214609619140625 : Int) * 40464167928233923752359042185479701754555976883181276847969974928115843089 = (1720305658955204985380085555984501533095628533919709760214609619140625 : Int) * 40464167928233923752359042185479701754555976883181276847969974928115843089 := rfl
  have hBridge19 : (q11EdgeS004G038082P07LogP2 * (q11EdgeS004G038082P07LogY ^ 2)) = q11EdgeS004G038082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P07LogY ^ 2) 2 q11EdgeS004G038082P07LogP2 q11EdgeS004G038082P07LogP3 q11EdgeS004G038082P07LogP2_exact hBridge19
theorem q11EdgeS004G038082P07LogP4_exact : (q11EdgeS004G038082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P07LogP4 := by
  have hBridge1 : q11EdgeS004G038082P07LogP4 = N3.frac (206129819963299295730025358346645895149757281132035354699460131021535579119376757965087890625) (138918734736698839542036070101029482679226230224276756116504209554829656032266160135489091016383681) := rfl
  have hBridge2 : q11EdgeS004G038082P07LogP3 = N3.frac (1720305658955204985380085555984501533095628533919709760214609619140625) (40464167928233923752359042185479701754555976883181276847969974928115843089) := rfl
  have hBridge3 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt4 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge8 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge10 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge9.trans hBridge8
  have hInt11 : (40464167928233923752359042185479701754555976883181276847969974928115843089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138918734736698839542036070101029482679226230224276756116504209554829656032266160135489091016383681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1720305658955204985380085555984501533095628533919709760214609619140625 : Int) * (119821625238673185800625 : Int) * (138918734736698839542036070101029482679226230224276756116504209554829656032266160135489091016383681 : Int) = (206129819963299295730025358346645895149757281132035354699460131021535579119376757965087890625 : Int) * 40464167928233923752359042185479701754555976883181276847969974928115843089 * 3433129651475376532586929 := rfl
  have hBridge15 : (q11EdgeS004G038082P07LogP3 * (q11EdgeS004G038082P07LogY ^ 2)) = N3.frac (206129819963299295730025358346645895149757281132035354699460131021535579119376757965087890625) (138918734736698839542036070101029482679226230224276756116504209554829656032266160135489091016383681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138918734736698839542036070101029482679226230224276756116504209554829656032266160135489091016383681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138918734736698839542036070101029482679226230224276756116504209554829656032266160135489091016383681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (206129819963299295730025358346645895149757281132035354699460131021535579119376757965087890625 : Int) * 138918734736698839542036070101029482679226230224276756116504209554829656032266160135489091016383681 = (206129819963299295730025358346645895149757281132035354699460131021535579119376757965087890625 : Int) * 138918734736698839542036070101029482679226230224276756116504209554829656032266160135489091016383681 := rfl
  have hBridge19 : (q11EdgeS004G038082P07LogP3 * (q11EdgeS004G038082P07LogY ^ 2)) = q11EdgeS004G038082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P07LogY ^ 2) 3 q11EdgeS004G038082P07LogP3 q11EdgeS004G038082P07LogP4 q11EdgeS004G038082P07LogP3_exact hBridge19
theorem q11EdgeS004G038082P07LogP5_exact : (q11EdgeS004G038082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P07LogP5 := by
  have hBridge1 : q11EdgeS004G038082P07LogP5 = N3.frac (24698810038157622794877112856560975507635398169674307826538406366773976193082259784966593393462428131198883056640625) (476926027370003170319550554705552371028346466414048678460552050899181293670783852030239958246911941346988637156329349505649) := rfl
  have hBridge2 : q11EdgeS004G038082P07LogP4 = N3.frac (206129819963299295730025358346645895149757281132035354699460131021535579119376757965087890625) (138918734736698839542036070101029482679226230224276756116504209554829656032266160135489091016383681) := rfl
  have hBridge3 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt4 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge8 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge10 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge9.trans hBridge8
  have hInt11 : (138918734736698839542036070101029482679226230224276756116504209554829656032266160135489091016383681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (476926027370003170319550554705552371028346466414048678460552050899181293670783852030239958246911941346988637156329349505649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206129819963299295730025358346645895149757281132035354699460131021535579119376757965087890625 : Int) * (119821625238673185800625 : Int) * (476926027370003170319550554705552371028346466414048678460552050899181293670783852030239958246911941346988637156329349505649 : Int) = (24698810038157622794877112856560975507635398169674307826538406366773976193082259784966593393462428131198883056640625 : Int) * 138918734736698839542036070101029482679226230224276756116504209554829656032266160135489091016383681 * 3433129651475376532586929 := rfl
  have hBridge15 : (q11EdgeS004G038082P07LogP4 * (q11EdgeS004G038082P07LogY ^ 2)) = N3.frac (24698810038157622794877112856560975507635398169674307826538406366773976193082259784966593393462428131198883056640625) (476926027370003170319550554705552371028346466414048678460552050899181293670783852030239958246911941346988637156329349505649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (476926027370003170319550554705552371028346466414048678460552050899181293670783852030239958246911941346988637156329349505649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (476926027370003170319550554705552371028346466414048678460552050899181293670783852030239958246911941346988637156329349505649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24698810038157622794877112856560975507635398169674307826538406366773976193082259784966593393462428131198883056640625 : Int) * 476926027370003170319550554705552371028346466414048678460552050899181293670783852030239958246911941346988637156329349505649 = (24698810038157622794877112856560975507635398169674307826538406366773976193082259784966593393462428131198883056640625 : Int) * 476926027370003170319550554705552371028346466414048678460552050899181293670783852030239958246911941346988637156329349505649 := rfl
  have hBridge19 : (q11EdgeS004G038082P07LogP4 * (q11EdgeS004G038082P07LogY ^ 2)) = q11EdgeS004G038082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P07LogY ^ 2) 4 q11EdgeS004G038082P07LogP4 q11EdgeS004G038082P07LogP5 q11EdgeS004G038082P07LogP4_exact hBridge19
theorem q11EdgeS004G038082P07LogP6_exact : (q11EdgeS004G038082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P07LogP6 := by
  have hBridge1 : q11EdgeS004G038082P07LogP6 = N3.frac (2959451560233302046710753489063396956138417968110864600225978097003045511170964796622380390580808719282478101579338538627684116363525390625) (1637348886124314873179663058606891284557854870153753925453947579802532020487820314523709704115111490991818076622295257907014655733837564805269061921) := rfl
  have hBridge2 : q11EdgeS004G038082P07LogP5 = N3.frac (24698810038157622794877112856560975507635398169674307826538406366773976193082259784966593393462428131198883056640625) (476926027370003170319550554705552371028346466414048678460552050899181293670783852030239958246911941346988637156329349505649) := rfl
  have hBridge3 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hInt4 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge8 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge10 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge9.trans hBridge8
  have hInt11 : (476926027370003170319550554705552371028346466414048678460552050899181293670783852030239958246911941346988637156329349505649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1637348886124314873179663058606891284557854870153753925453947579802532020487820314523709704115111490991818076622295257907014655733837564805269061921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24698810038157622794877112856560975507635398169674307826538406366773976193082259784966593393462428131198883056640625 : Int) * (119821625238673185800625 : Int) * (1637348886124314873179663058606891284557854870153753925453947579802532020487820314523709704115111490991818076622295257907014655733837564805269061921 : Int) = (2959451560233302046710753489063396956138417968110864600225978097003045511170964796622380390580808719282478101579338538627684116363525390625 : Int) * 476926027370003170319550554705552371028346466414048678460552050899181293670783852030239958246911941346988637156329349505649 * 3433129651475376532586929 := rfl
  have hBridge15 : (q11EdgeS004G038082P07LogP5 * (q11EdgeS004G038082P07LogY ^ 2)) = N3.frac (2959451560233302046710753489063396956138417968110864600225978097003045511170964796622380390580808719282478101579338538627684116363525390625) (1637348886124314873179663058606891284557854870153753925453947579802532020487820314523709704115111490991818076622295257907014655733837564805269061921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1637348886124314873179663058606891284557854870153753925453947579802532020487820314523709704115111490991818076622295257907014655733837564805269061921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1637348886124314873179663058606891284557854870153753925453947579802532020487820314523709704115111490991818076622295257907014655733837564805269061921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2959451560233302046710753489063396956138417968110864600225978097003045511170964796622380390580808719282478101579338538627684116363525390625 : Int) * 1637348886124314873179663058606891284557854870153753925453947579802532020487820314523709704115111490991818076622295257907014655733837564805269061921 = (2959451560233302046710753489063396956138417968110864600225978097003045511170964796622380390580808719282478101579338538627684116363525390625 : Int) * 1637348886124314873179663058606891284557854870153753925453947579802532020487820314523709704115111490991818076622295257907014655733837564805269061921 := rfl
  have hBridge19 : (q11EdgeS004G038082P07LogP5 * (q11EdgeS004G038082P07LogY ^ 2)) = q11EdgeS004G038082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P07LogY ^ 2) 5 q11EdgeS004G038082P07LogP5 q11EdgeS004G038082P07LogP6 q11EdgeS004G038082P07LogP5_exact hBridge19
def q11EdgeS004G038082P07LogPositive : QI := ⟨((346420599543 : Rat) / 1099511627776), ((86605150271 : Rat) / 274877906944)⟩
theorem q11EdgeS004G038082P07LogPositive_exact : logPos q11EdgeS004G038082P07LogArgument q11EdgeS004G038082P07LogK = q11EdgeS004G038082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082P07LogArgument q11EdgeS004G038082P07LogK q11EdgeS004G038082P07LogDown q11EdgeS004G038082P07LogUp q11EdgeS004G038082P07LogY q11EdgeS004G038082P07LogH0 q11EdgeS004G038082P07LogP6 q11EdgeS004G038082P07LogPositive
    q11EdgeS004G038082P07LogDown_exact q11EdgeS004G038082P07LogUp_exact q11EdgeS004G038082P07LogY_exact q11EdgeS004G038082P07LogH0_exact q11EdgeS004G038082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P07LogDown = N3.frac (753359023801) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082P07LogUp = N3.frac (376679511901) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G038082P07LogY = N3.frac (-346152603975) (1852870651577) := rfl
  have hBridge7 : q11EdgeS004G038082P07LogH0 = N3.frac (37159713742941700585540930337465025611082336342783968903450417958171721734491456632593772513724950681090413820762884979184348) (36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973) := rfl
  have hBridge8 : q11EdgeS004G038082P07LogP6 = N3.frac (2959451560233302046710753489063396956138417968110864600225978097003045511170964796622380390580808719282478101579338538627684116363525390625) (1637348886124314873179663058606891284557854870153753925453947579802532020487820314523709704115111490991818076622295257907014655733837564805269061921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753359023801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753359023800 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852870651577 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852870651576 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346152603975 : Int) * 1 < (0 : Int) * 1852870651577 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346152603974 rfl
  have hBridge16 : q11EdgeS004G038082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G038082P07LogY) = N3.frac (346152603975) (1852870651577) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346152603975) (1852870651577))
  have hInt18 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346152603975 : Int) * (37159713742941700585540930337465025611082336342783968903450417958171721734491456632593772513724950681090413820762884979184348 : Int) * (68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421 : Int) = (-12862931675084863434299775270257594115766216343181449036814787538523244108603321285763119213994673105187896536467401556578075731762583300 : Int) * 1852870651577 * 36723304107490244114605392712327532569182677913881748241462507919236959612650356606328476785012219483718125061037359911934973 := rfl
  have hBridge22 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogH0) = N3.frac (-12862931675084863434299775270257594115766216343181449036814787538523244108603321285763119213994673105187896536467401556578075731762583300) (68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12862931675084863434299775270257594115766216343181449036814787538523244108603321285763119213994673105187896536467401556578075731762583300 : Int) * (68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421 : Int) = (-25725863350169726868599550540515188231532432686362898073629575077046488217206642571526238427989346210375793072934803113156151463525166600 : Int) * 1 * 68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogH0)) = N3.frac (-25725863350169726868599550540515188231532432686362898073629575077046488217206642571526238427989346210375793072934803113156151463525166600) (68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1637348886124314873179663058606891284557854870153753925453947579802532020487820314523709704115111490991818076622295257907014655733837564805269061921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3033795697492034473291114413186267392321115071615188766028377337695519709795673939564043075878964506526009925606999125843447506448443947787417849884362829299417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346152603975 : Int) * (2959451560233302046710753489063396956138417968110864600225978097003045511170964796622380390580808719282478101579338538627684116363525390625 : Int) * (3033795697492034473291114413186267392321115071615188766028377337695519709795673939564043075878964506526009925606999125843447506448443947787417849884362829299417 : Int) = (1024421863912634061981624403873611540226402240198504292856869691718919347197264415763893256962524500841014588452602595204043979902981221675872802734375 : Int) * 1852870651577 * 1637348886124314873179663058606891284557854870153753925453947579802532020487820314523709704115111490991818076622295257907014655733837564805269061921 := rfl
  have hBridge32 : ((-q11EdgeS004G038082P07LogY) * q11EdgeS004G038082P07LogP6) = N3.frac (1024421863912634061981624403873611540226402240198504292856869691718919347197264415763893256962524500841014588452602595204043979902981221675872802734375) (3033795697492034473291114413186267392321115071615188766028377337695519709795673939564043075878964506526009925606999125843447506448443947787417849884362829299417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852870651577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346152603975 : Int) * (-346152603975 : Int) * (3433129651475376532586929 : Int) = (119821625238673185800625 : Int) * 1852870651577 * 1852870651577 := rfl
  have hBridge37 : (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) = N3.frac (119821625238673185800625) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G038082P07LogY ^ 2) = (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogY) := pow_two q11EdgeS004G038082P07LogY
  have hBridge39 : (q11EdgeS004G038082P07LogY ^ 2) = N3.frac (119821625238673185800625) (3433129651475376532586929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3433129651475376532586929 - (119821625238673185800625 : Int) * 1) * (3433129651475376532586929 : Int) = (3313308026236703346786304 : Int) * 1 * 3433129651475376532586929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G038082P07LogY ^ 2)) = N3.frac (3313308026236703346786304) (3433129651475376532586929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3033795697492034473291114413186267392321115071615188766028377337695519709795673939564043075878964506526009925606999125843447506448443947787417849884362829299417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3433129651475376532586929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2927911455410069828176144899277467616554847484180583072889388856169425480441988568932695606821778253607741653164221735984476914004747933278915237846489384353792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3313308026236703346786304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1024421863912634061981624403873611540226402240198504292856869691718919347197264415763893256962524500841014588452602595204043979902981221675872802734375 : Int) * 3433129651475376532586929 * (2927911455410069828176144899277467616554847484180583072889388856169425480441988568932695606821778253607741653164221735984476914004747933278915237846489384353792 : Int) = (1024421863912634061981624403873611540226402240198504292856869691718919347197264415763893256962524500841014588452602595204043979902981221675872802734375 : Int) * 3033795697492034473291114413186267392321115071615188766028377337695519709795673939564043075878964506526009925606999125843447506448443947787417849884362829299417 * (3313308026236703346786304 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G038082P07LogY) * q11EdgeS004G038082P07LogP6) / ((1 : Rat) - (q11EdgeS004G038082P07LogY ^ 2))) = N3.frac (1024421863912634061981624403873611540226402240198504292856869691718919347197264415763893256962524500841014588452602595204043979902981221675872802734375) (2927911455410069828176144899277467616554847484180583072889388856169425480441988568932695606821778253607741653164221735984476914004747933278915237846489384353792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2927911455410069828176144899277467616554847484180583072889388856169425480441988568932695606821778253607741653164221735984476914004747933278915237846489384353792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1463955727705034914088072449638733808277423742090291536444694428084712740220994284466347803410889126803870826582110867992238457002373966639457618923244692176896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1024421863912634061981624403873611540226402240198504292856869691718919347197264415763893256962524500841014588452602595204043979902981221675872802734375 : Int) * (1463955727705034914088072449638733808277423742090291536444694428084712740220994284466347803410889126803870826582110867992238457002373966639457618923244692176896 : Int) = (1024421863912634061981624403873611540226402240198504292856869691718919347197264415763893256962524500841014588452602595204043979902981221675872802734375 : Int) * 1 * 2927911455410069828176144899277467616554847484180583072889388856169425480441988568932695606821778253607741653164221735984476914004747933278915237846489384353792 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G038082P07LogY) * q11EdgeS004G038082P07LogP6) / ((1 : Rat) - (q11EdgeS004G038082P07LogY ^ 2)))) = N3.frac (1024421863912634061981624403873611540226402240198504292856869691718919347197264415763893256962524500841014588452602595204043979902981221675872802734375) (1463955727705034914088072449638733808277423742090291536444694428084712740220994284466347803410889126803870826582110867992238457002373966639457618923244692176896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G038082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G038082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G038082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G038082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((376679511901 : Int) * 1099511627776 - (753359023801 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G038082P07LogUp - q11EdgeS004G038082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753359023801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753359023801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753359023801 : Int) = (1 : Int) * 1099511627776 * (753359023801 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G038082P07LogUp - q11EdgeS004G038082P07LogDown) / q11EdgeS004G038082P07LogDown) = N3.frac (1) (753359023801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1463955727705034914088072449638733808277423742090291536444694428084712740220994284466347803410889126803870826582110867992238457002373966639457618923244692176896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25725863350169726868599550540515188231532432686362898073629575077046488217206642571526238427989346210375793072934803113156151463525166600 : Int) * 1463955727705034914088072449638733808277423742090291536444694428084712740220994284466347803410889126803870826582110867992238457002373966639457618923244692176896 - (1024421863912634061981624403873611540226402240198504292856869691718919347197264415763893256962524500841014588452602595204043979902981221675872802734375 : Int) * 68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421) * (112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992 : Int) = (-42618854838873484746228338502223621200848343650164840009067607824504298651040560280537116910967521128409899237708219085810740014974279376406289073943773909670075 : Int) * 68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421 * 1463955727705034914088072449638733808277423742090291536444694428084712740220994284466347803410889126803870826582110867992238457002373966639457618923244692176896 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P07LogY) * q11EdgeS004G038082P07LogP6) / ((1 : Rat) - (q11EdgeS004G038082P07LogY ^ 2))))) = N3.frac (-42618854838873484746228338502223621200848343650164840009067607824504298651040560280537116910967521128409899237708219085810740014974279376406289073943773909670075) (112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G038082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53751273647922367279425420104113818758660139151073669579621062737714233873852043106035604888266784078549410651599186341954403490630529132479780510468407296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42618854838873484746228338502223621200848343650164840009067607824504298651040560280537116910967521128409899237708219085810740014974279376406289073943773909670075 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992) * (53751273647922367279425420104113818758660139151073669579621062737714233873852043106035604888266784078549410651599186341954403490630529132479780510468407296000000000000000000000 : Int) = (16935290153323540015907681491414863757624356198803450161270121254035186780902935047614589982259471313378517466741403078274079053801287134667745129684631807717847454913316322057 : Int) * 112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P07LogY) * q11EdgeS004G038082P07LogP6) / ((1 : Rat) - (q11EdgeS004G038082P07LogY ^ 2))))) + ((q11EdgeS004G038082P07LogK : Rat) * L2.lo)) = N3.frac (16935290153323540015907681491414863757624356198803450161270121254035186780902935047614589982259471313378517466741403078274079053801287134667745129684631807717847454913316322057) (53751273647922367279425420104113818758660139151073669579621062737714233873852043106035604888266784078549410651599186341954403490630529132479780510468407296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1463955727705034914088072449638733808277423742090291536444694428084712740220994284466347803410889126803870826582110867992238457002373966639457618923244692176896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25725863350169726868599550540515188231532432686362898073629575077046488217206642571526238427989346210375793072934803113156151463525166600 : Int) * 1463955727705034914088072449638733808277423742090291536444694428084712740220994284466347803410889126803870826582110867992238457002373966639457618923244692176896 + (1024421863912634061981624403873611540226402240198504292856869691718919347197264415763893256962524500841014588452602595204043979902981221675872802734375 : Int) * 68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421) * (112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992 : Int) = (-42618854681112517703682692957053463004312166455298895018497946724546366126326980812158396883327959556181126108191972464109940353551506471347180935859362288576325 : Int) * 68043532409705769058799683457128282591698197256635801957486510975733107850151899777049251262335509262703736924449065955566812761363902421 * 1463955727705034914088072449638733808277423742090291536444694428084712740220994284466347803410889126803870826582110867992238457002373966639457618923244692176896 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P07LogY) * q11EdgeS004G038082P07LogP6) / ((1 : Rat) - (q11EdgeS004G038082P07LogY ^ 2))))) = N3.frac (-42618854681112517703682692957053463004312166455298895018497946724546366126326980812158396883327959556181126108191972464109940353551506471347180935859362288576325) (112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753359023801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42618854681112517703682692957053463004312166455298895018497946724546366126326980812158396883327959556181126108191972464109940353551506471347180935859362288576325 : Int) * 753359023801 + (1 : Int) * 112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992) * (112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992 : Int) = (-42618854680962888393523843753295345453482845141093204200798409988090615804661998413263885124902515088697981031014209841324662216669890368971238068273759614084933 : Int) * 112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992 * 753359023801 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P07LogY) * q11EdgeS004G038082P07LogP6) / ((1 : Rat) - (q11EdgeS004G038082P07LogY ^ 2))))) + ((q11EdgeS004G038082P07LogUp - q11EdgeS004G038082P07LogDown) / q11EdgeS004G038082P07LogDown)) = N3.frac (-42618854680962888393523843753295345453482845141093204200798409988090615804661998413263885124902515088697981031014209841324662216669890368971238068273759614084933) (112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G038082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53751273647922367279425420104113818758660139151073669579621062737714233873852043106035604888266784078549410651599186341954403490630529132479780510468407296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42618854680962888393523843753295345453482845141093204200798409988090615804661998413263885124902515088697981031014209841324662216669890368971238068273759614084933 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992) * (53751273647922367279425420104113818758660139151073669579621062737714233873852043106035604888266784078549410651599186341954403490630529132479780510468407296000000000000000000000 : Int) = (16935290228621180030945799539110769173993927926410136901910074611996190701784589471440690649765700046258073639854581191853817600149482947022049141439238574903239947520952698103 : Int) * 112724591033287688384781578622182503237361628140952448306241470962522880997016559903908780862638462763898053646822536835402361189182795431238236657089841297620992 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P07LogY) * q11EdgeS004G038082P07LogP6) / ((1 : Rat) - (q11EdgeS004G038082P07LogY ^ 2))))) + ((q11EdgeS004G038082P07LogUp - q11EdgeS004G038082P07LogDown) / q11EdgeS004G038082P07LogDown)) + ((q11EdgeS004G038082P07LogK : Rat) * L2.hi)) = N3.frac (16935290228621180030945799539110769173993927926410136901910074611996190701784589471440690649765700046258073639854581191853817600149482947022049141439238574903239947520952698103) (53751273647922367279425420104113818758660139151073669579621062737714233873852043106035604888266784078549410651599186341954403490630529132479780510468407296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53751273647922367279425420104113818758660139151073669579621062737714233873852043106035604888266784078549410651599186341954403490630529132479780510468407296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (346420599543 : Int) * 53751273647922367279425420104113818758660139151073669579621062737714233873852043106035604888266784078549410651599186341954403490630529132479780510468407296000000000000000000000 ≤ (16935290153323540015907681491414863757624356198803450161270121254035186780902935047614589982259471313378517466741403078274079053801287134667745129684631807717847454913316322057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26506930010927969745949644380538386799669682369591403307340769866039381590383729982893399542376702210187616736448329519199212709526129701533493194440429150599198243281522655232 rfl
  have hInt115 : (16935290153323540015907681491414863757624356198803450161270121254035186780902935047614589982259471313378517466741403078274079053801287134667745129684631807717847454913316322057 : Int) * 1099511627776 < ((346420599543 : Int)+1) * 53751273647922367279425420104113818758660139151073669579621062737714233873852043106035604888266784078549410651599186341954403490630529132479780510468407296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27244343636994397533475775723575431958990456781482266272280292871674852283468313123142205345890081868361793915150856822755190781104399430946287316027978145400801756718477344767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P07LogY) * q11EdgeS004G038082P07LogP6) / ((1 : Rat) - (q11EdgeS004G038082P07LogY ^ 2))))) + ((q11EdgeS004G038082P07LogK : Rat) * L2.lo))) = N3.frac (346420599543) 1099511627776 := root129_rdn_cert (346420599543 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53751273647922367279425420104113818758660139151073669579621062737714233873852043106035604888266784078549410651599186341954403490630529132479780510468407296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((346420601084 : Int)-1) * 53751273647922367279425420104113818758660139151073669579621062737714233873852043106035604888266784078549410651599186341954403490630529132479780510468407296000000000000000000000 < (16935290228621180030945799539110769173993927926410136901910074611996190701784589471440690649765700046258073639854581191853817600149482947022049141439238574903239947520952698103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40176252836316652740570854647900345079872004619291299243324783165825388455184689572675576318911920896194926412376702377214635260978720486546231527889154827071516957528637308927 rfl
  have hInt119 : (16935290228621180030945799539110769173993927926410136901910074611996190701784589471440690649765700046258073639854581191853817600149482947022049141439238574903239947520952698103 : Int) * 1099511627776 ≤ (346420601084 : Int) * 53751273647922367279425420104113818758660139151073669579621062737714233873852043106035604888266784078549410651599186341954403490630529132479780510468407296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13575020811605714538854565456213473678788134531782370336296279571888845418667353533360028569354863182354484239222483964739768229651808645933548982579252468928483042471362691072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P07LogY) * q11EdgeS004G038082P07LogP6) / ((1 : Rat) - (q11EdgeS004G038082P07LogY ^ 2))))) + ((q11EdgeS004G038082P07LogUp - q11EdgeS004G038082P07LogDown) / q11EdgeS004G038082P07LogDown)) + ((q11EdgeS004G038082P07LogK : Rat) * L2.hi))) = N3.frac (346420601084) 1099511627776 := root129_rup_cert (346420601084 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G038082P07LogPositive.lo = N3.frac (346420599543) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G038082P07LogPositive.hi = N3.frac (86605150271) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (346420599543 : Int) * 1099511627776 = (346420599543 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P07LogY) * q11EdgeS004G038082P07LogP6) / ((1 : Rat) - (q11EdgeS004G038082P07LogY ^ 2))))) + ((q11EdgeS004G038082P07LogK : Rat) * L2.lo))) = q11EdgeS004G038082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (346420601084 : Int) * 274877906944 = (86605150271 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G038082P07LogY * q11EdgeS004G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P07LogY) * q11EdgeS004G038082P07LogP6) / ((1 : Rat) - (q11EdgeS004G038082P07LogY ^ 2))))) + ((q11EdgeS004G038082P07LogUp - q11EdgeS004G038082P07LogDown) / q11EdgeS004G038082P07LogDown)) + ((q11EdgeS004G038082P07LogK : Rat) * L2.hi))) = q11EdgeS004G038082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G038082P07LogValue : QI := ⟨((346420599543 : Rat) / 1099511627776), ((86605150271 : Rat) / 274877906944)⟩
theorem q11EdgeS004G038082P07LogValue_exact : logI q11EdgeS004G038082P07LogArgument = q11EdgeS004G038082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082P07LogArgument q11EdgeS004G038082P07LogK q11EdgeS004G038082P07LogPositive q11EdgeS004G038082P07LogValue q11EdgeS004G038082P07LogK_exact q11EdgeS004G038082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P07LogArgument = N3.frac (1707584520098188299118013258487797187449) (1246091820726117395756775992286469140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1246091820726117395756775992286469140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1246091820726117395756775992286469140624 rfl
  have hInt7 : (0 : Int) * 1246091820726117395756775992286469140625 < (1707584520098188299118013258487797187449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1707584520098188299118013258487797187448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P07LogPositive.lo = N3.frac (346420599543) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G038082P07LogPositive.hi = N3.frac (86605150271) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G038082P07LogValue.lo = N3.frac (346420599543) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G038082P07LogValue.hi = N3.frac (86605150271) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (346420599543 : Int) * 1099511627776 = (346420599543 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G038082P07LogPositive.lo = q11EdgeS004G038082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86605150271 : Int) * 274877906944 = (86605150271 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G038082P07LogPositive.hi = q11EdgeS004G038082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082P07AtanMagnitude : Rat := ((18900407113468884107 : Rat) / 36747232971250000000)
def q11EdgeS004G038082P07AtanReduced : Rat := ((18900407113468884107 : Rat) / 36747232971250000000)
def q11EdgeS004G038082P07AtanRatio : Rat := ((1053581255687768214 : Rat) / 92394873055968884107)
def q11EdgeS004G038082P07AtanDown : Rat := ((6268880529 : Rat) / 549755813888)
def q11EdgeS004G038082P07AtanUp : Rat := ((12537761059 : Rat) / 1099511627776)
def q11EdgeS004G038082P07AtanIndex : Nat := 2
theorem q11EdgeS004G038082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082P07AtanArgument = q11EdgeS004G038082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082P07AtanArgument = N3.frac (18900407113468884107) (36747232971250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (36747232971250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36747232971249999999 rfl
  have hInt5 : (0 : Int) * 36747232971250000000 ≤ (18900407113468884107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18900407113468884107 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P07AtanMagnitude = N3.frac (18900407113468884107) (36747232971250000000) := rfl
  have hInt8 : (36747232971250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36747232971250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18900407113468884107 : Int) * 36747232971250000000 = (18900407113468884107 : Int) * 36747232971250000000 := rfl
  have hBridge11 : q11EdgeS004G038082P07AtanArgument = q11EdgeS004G038082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082P07AtanMagnitude = q11EdgeS004G038082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G038082P07AtanMagnitude = N3.frac (18900407113468884107) (36747232971250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (36747232971250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36747232971249999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (18900407113468884107 : Int) * 1 ≤ (1 : Int) * 36747232971250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17846825857781115893 rfl
  have hBridge6 : q11EdgeS004G038082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P07AtanReduced = N3.frac (18900407113468884107) (36747232971250000000) := rfl
  have hInt8 : (36747232971250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36747232971250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18900407113468884107 : Int) * 36747232971250000000 = (18900407113468884107 : Int) * 36747232971250000000 := rfl
  have hBridge11 : q11EdgeS004G038082P07AtanMagnitude = q11EdgeS004G038082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P07AtanIndex_exact : atIdx q11EdgeS004G038082P07AtanReduced = q11EdgeS004G038082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G038082P07AtanReduced = N3.frac (18900407113468884107) (36747232971250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (36747232971250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36747232971249999999 rfl
  have hInt12 : (1 : Int) * 36747232971250000000 ≤ (18900407113468884107 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114456023936501072856 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (36747232971250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36747232971249999999 rfl
  have hInt24 : (3 : Int) * 36747232971250000000 ≤ (18900407113468884107 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40961557994001072856 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (36747232971250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36747232971249999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (18900407113468884107 : Int) * 8 < (5 : Int) * 36747232971250000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32532907948498927143 rfl
  have hBridge37 : q11EdgeS004G038082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G038082P07AtanIndex]
theorem q11EdgeS004G038082P07AtanRatio_exact : (q11EdgeS004G038082P07AtanReduced - (q11EdgeS004G038082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082P07AtanReduced * ((q11EdgeS004G038082P07AtanIndex : Rat) / 4)) = q11EdgeS004G038082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G038082P07AtanReduced = N3.frac (18900407113468884107) (36747232971250000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G038082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G038082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G038082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (36747232971250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36747232971250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((18900407113468884107 : Int) * 2 - (1 : Int) * 36747232971250000000) * (36747232971250000000 : Int) = (526790627843884107 : Int) * 36747232971250000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G038082P07AtanReduced - ((q11EdgeS004G038082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (526790627843884107) (36747232971250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (36747232971250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18900407113468884107 : Int) * (1 : Int) * (73494465942500000000 : Int) = (18900407113468884107 : Int) * 36747232971250000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G038082P07AtanReduced * ((q11EdgeS004G038082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (18900407113468884107) (73494465942500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 73494465942500000000 + (18900407113468884107 : Int) * 1) * (73494465942500000000 : Int) = (92394873055968884107 : Int) * 1 * 73494465942500000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082P07AtanReduced * ((q11EdgeS004G038082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (92394873055968884107) (73494465942500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36747232971250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92394873055968884107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92394873055968884107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (526790627843884107 : Int) * 73494465942500000000 * (92394873055968884107 : Int) = (1053581255687768214 : Int) * 36747232971250000000 * (92394873055968884107 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P07AtanReduced - ((q11EdgeS004G038082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P07AtanReduced * ((q11EdgeS004G038082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1053581255687768214) (92394873055968884107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082P07AtanRatio = N3.frac (1053581255687768214) (92394873055968884107) := rfl
  have hInt35 : (92394873055968884107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (92394873055968884107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1053581255687768214 : Int) * 92394873055968884107 = (1053581255687768214 : Int) * 92394873055968884107 := rfl
  have hBridge38 : ((q11EdgeS004G038082P07AtanReduced - ((q11EdgeS004G038082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P07AtanReduced * ((q11EdgeS004G038082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082P07AtanDown_exact : rdn q11EdgeS004G038082P07AtanRatio = q11EdgeS004G038082P07AtanDown := by
  have hBridge1 : q11EdgeS004G038082P07AtanRatio = N3.frac (1053581255687768214) (92394873055968884107) := rfl
  have hInt2 : 0 < (92394873055968884107 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12537761058 : Int) * 92394873055968884107 ≤ (1053581255687768214 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75559957771272606858 rfl
  have hInt4 : (1053581255687768214 : Int) * 1099511627776 < ((12537761058 : Int)+1) * 92394873055968884107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16834915284696277248 rfl
  have hBridge5 : (rdn q11EdgeS004G038082P07AtanRatio) = N3.frac (12537761058) 1099511627776 := root129_rdn_cert (12537761058 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12537761058 : Int) * 549755813888 = (6268880529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082P07AtanRatio) = q11EdgeS004G038082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082P07AtanUp_exact : rup q11EdgeS004G038082P07AtanRatio = q11EdgeS004G038082P07AtanUp := by
  have hBridge1 : q11EdgeS004G038082P07AtanRatio = N3.frac (1053581255687768214) (92394873055968884107) := rfl
  have hInt2 : 0 < (92394873055968884107 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12537761059 : Int)-1) * 92394873055968884107 < (1053581255687768214 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75559957771272606857 rfl
  have hInt4 : (1053581255687768214 : Int) * 1099511627776 ≤ (12537761059 : Int) * 92394873055968884107 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16834915284696277249 rfl
  have hBridge5 : (rup q11EdgeS004G038082P07AtanRatio) = N3.frac (12537761059) 1099511627776 := root129_rup_cert (12537761059 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P07AtanUp = N3.frac (12537761059) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12537761059 : Int) * 1099511627776 = (12537761059 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082P07AtanRatio) = q11EdgeS004G038082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082P07AtanH0 : Rat := ((970823355731506433983847651567940706228990366005948769091929013589902956089464133233387641145183201319443875694887038973 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G038082P07AtanH1 : Rat := ((3212073659269773113328411182529777590985097844588673352648573154334427014499607615047640676451561 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G038082P07AtanH2 : Rat := ((2125540460751534138011424213993805399389645365969091714252255938213249213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G038082P07AtanH3 : Rat := ((1004680769126062006938719896351412018627617898951 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G038082P07AtanH4 : Rat := ((3324192314172448352563415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G038082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P07AtanP1 : Rat := ((39298863086875319841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G038082P07AtanP2 : Rat := ((1544400639920971592572602763476048265281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G038082P07AtanP3 : Rat := ((60693189299536892999182013623486629649487841492040090740321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G038082P07AtanP4 : Rat := ((2385173336588306553988139397936865825841781003347769067973137093683049350008961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G038082P07AtanP5 : Rat := ((93734600393049443159516273442699517055396405471673845684829331858841076438097300073558643091095201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G038082P07AtanP6 : Rat := ((3683663227349419608266611864105112509105121479967558082644636900606156688448463355409103018671806769665323485855183041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G038082P07AtanH6_exact : hsum (-q11EdgeS004G038082P07AtanDown ^ 2) 6 0 = q11EdgeS004G038082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge8 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (-39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082P07AtanH5_exact : hsum (-q11EdgeS004G038082P07AtanDown ^ 2) 5 1 = q11EdgeS004G038082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge8 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (-39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-39298863086875319841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH6)) = q11EdgeS004G038082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P07AtanDown ^ 2) 5 0 q11EdgeS004G038082P07AtanH6 q11EdgeS004G038082P07AtanH5 q11EdgeS004G038082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b0b448d851b12d78 : q11EdgeS004G038082P07AtanH4 = N3.frac (3324192314172448352563415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanH4_exact : hsum (-q11EdgeS004G038082P07AtanDown ^ 2) 4 2 = q11EdgeS004G038082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge8 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (-39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P07AtanH4 = N3.frac (3324192314172448352563415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0b448d851b12d78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-39298863086875319841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-39298863086875319841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH5) = N3.frac (-39298863086875319841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-39298863086875319841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324192314172448352563415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH5)) = N3.frac (3324192314172448352563415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324192314172448352563415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324192314172448352563415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH5)) = q11EdgeS004G038082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P07AtanDown ^ 2) 4 1 q11EdgeS004G038082P07AtanH5 q11EdgeS004G038082P07AtanH4 q11EdgeS004G038082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c1f5c790d960b8db : q11EdgeS004G038082P07AtanH3 = N3.frac (1004680769126062006938719896351412018627617898951) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanH3_exact : hsum (-q11EdgeS004G038082P07AtanDown ^ 2) 3 3 = q11EdgeS004G038082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge8 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (-39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P07AtanH3 = N3.frac (1004680769126062006938719896351412018627617898951) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c1f5c790d960b8db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P07AtanH4 = N3.frac (3324192314172448352563415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0b448d851b12d78
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-39298863086875319841 : Int) * (3324192314172448352563415 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-14515219847678475187632305861793912262246335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH4) = N3.frac (-14515219847678475187632305861793912262246335) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-14515219847678475187632305861793912262246335 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004680769126062006938719896351412018627617898951 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH4)) = N3.frac (1004680769126062006938719896351412018627617898951) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004680769126062006938719896351412018627617898951 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004680769126062006938719896351412018627617898951 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH4)) = q11EdgeS004G038082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P07AtanDown ^ 2) 3 2 q11EdgeS004G038082P07AtanH4 q11EdgeS004G038082P07AtanH3 q11EdgeS004G038082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9d07eb13f604da0d : q11EdgeS004G038082P07AtanH2 = N3.frac (2125540460751534138011424213993805399389645365969091714252255938213249213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanH2_exact : hsum (-q11EdgeS004G038082P07AtanDown ^ 2) 2 4 = q11EdgeS004G038082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge8 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (-39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P07AtanH2 = N3.frac (2125540460751534138011424213993805399389645365969091714252255938213249213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9d07eb13f604da0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P07AtanH3 = N3.frac (1004680769126062006938719896351412018627617898951) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c1f5c790d960b8db
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-39298863086875319841 : Int) * (1004680769126062006938719896351412018627617898951 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-39482811991901703696118317503687993059239491877468947560304543386791 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH3) = N3.frac (-39482811991901703696118317503687993059239491877468947560304543386791) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-39482811991901703696118317503687993059239491877468947560304543386791 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125540460751534138011424213993805399389645365969091714252255938213249213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH3)) = N3.frac (2125540460751534138011424213993805399389645365969091714252255938213249213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125540460751534138011424213993805399389645365969091714252255938213249213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125540460751534138011424213993805399389645365969091714252255938213249213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH3)) = q11EdgeS004G038082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P07AtanDown ^ 2) 2 3 q11EdgeS004G038082P07AtanH3 q11EdgeS004G038082P07AtanH2 q11EdgeS004G038082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_648b92d624287024 : q11EdgeS004G038082P07AtanH1 = N3.frac (3212073659269773113328411182529777590985097844588673352648573154334427014499607615047640676451561) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanH1_exact : hsum (-q11EdgeS004G038082P07AtanDown ^ 2) 1 5 = q11EdgeS004G038082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge8 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (-39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P07AtanH1 = N3.frac (3212073659269773113328411182529777590985097844588673352648573154334427014499607615047640676451561) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_648b92d624287024
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P07AtanH2 = N3.frac (2125540460751534138011424213993805399389645365969091714252255938213249213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9d07eb13f604da0d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-39298863086875319841 : Int) * (2125540460751534138011424213993805399389645365969091714252255938213249213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-83531323552688424492310088091797955541917828920492384864962893152706658394612378443216535133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH2) = N3.frac (-83531323552688424492310088091797955541917828920492384864962893152706658394612378443216535133) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-83531323552688424492310088091797955541917828920492384864962893152706658394612378443216535133 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212073659269773113328411182529777590985097844588673352648573154334427014499607615047640676451561 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH2)) = N3.frac (3212073659269773113328411182529777590985097844588673352648573154334427014499607615047640676451561) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212073659269773113328411182529777590985097844588673352648573154334427014499607615047640676451561 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212073659269773113328411182529777590985097844588673352648573154334427014499607615047640676451561 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH2)) = q11EdgeS004G038082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P07AtanDown ^ 2) 1 4 q11EdgeS004G038082P07AtanH2 q11EdgeS004G038082P07AtanH1 q11EdgeS004G038082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_143af6dfd2fad314 : q11EdgeS004G038082P07AtanH0 = N3.frac (970823355731506433983847651567940706228990366005948769091929013589902956089464133233387641145183201319443875694887038973) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanH0_exact : hsum (-q11EdgeS004G038082P07AtanDown ^ 2) 0 6 = q11EdgeS004G038082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge8 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (-39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P07AtanH0 = N3.frac (970823355731506433983847651567940706228990366005948769091929013589902956089464133233387641145183201319443875694887038973) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_143af6dfd2fad314
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P07AtanH1 = N3.frac (3212073659269773113328411182529777590985097844588673352648573154334427014499607615047640676451561) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_648b92d624287024
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-39298863086875319841 : Int) * (3212073659269773113328411182529777590985097844588673352648573154334427014499607615047640676451561 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-42076947653533806707896499597937928174409618319836806316935890711628360227136231859879375181120070031437986272907267 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH1) = N3.frac (-42076947653533806707896499597937928174409618319836806316935890711628360227136231859879375181120070031437986272907267) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-42076947653533806707896499597937928174409618319836806316935890711628360227136231859879375181120070031437986272907267 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970823355731506433983847651567940706228990366005948769091929013589902956089464133233387641145183201319443875694887038973 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH1)) = N3.frac (970823355731506433983847651567940706228990366005948769091929013589902956089464133233387641145183201319443875694887038973) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970823355731506433983847651567940706228990366005948769091929013589902956089464133233387641145183201319443875694887038973 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970823355731506433983847651567940706228990366005948769091929013589902956089464133233387641145183201319443875694887038973 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P07AtanDown ^ 2)) * q11EdgeS004G038082P07AtanH1)) = q11EdgeS004G038082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P07AtanDown ^ 2) 0 5 q11EdgeS004G038082P07AtanH1 q11EdgeS004G038082P07AtanH0 q11EdgeS004G038082P07AtanH1_exact hBridge33
theorem q11EdgeS004G038082P07AtanP0_exact : (q11EdgeS004G038082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G038082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0ab7bbf9769c1511 : q11EdgeS004G038082P07AtanP1 = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanP1_exact : (q11EdgeS004G038082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G038082P07AtanP1 = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0ab7bbf9769c1511
  have hBridge2 : q11EdgeS004G038082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge10 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (39298863086875319841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P07AtanP0 * (q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39298863086875319841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (39298863086875319841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P07AtanP0 * (q11EdgeS004G038082P07AtanDown ^ 2)) = q11EdgeS004G038082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P07AtanDown ^ 2) 0 q11EdgeS004G038082P07AtanP0 q11EdgeS004G038082P07AtanP1 q11EdgeS004G038082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_31c5d32bdd676a3b : q11EdgeS004G038082P07AtanP2 = N3.frac (1544400639920971592572602763476048265281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanP2_exact : (q11EdgeS004G038082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G038082P07AtanP2 = N3.frac (1544400639920971592572602763476048265281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_31c5d32bdd676a3b
  have hBridge2 : q11EdgeS004G038082P07AtanP1 = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0ab7bbf9769c1511
  have hBridge3 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge10 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39298863086875319841 : Int) * (39298863086875319841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1544400639920971592572602763476048265281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P07AtanP1 * (q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (1544400639920971592572602763476048265281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1544400639920971592572602763476048265281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1544400639920971592572602763476048265281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P07AtanP1 * (q11EdgeS004G038082P07AtanDown ^ 2)) = q11EdgeS004G038082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P07AtanDown ^ 2) 1 q11EdgeS004G038082P07AtanP1 q11EdgeS004G038082P07AtanP2 q11EdgeS004G038082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a3c2b768e0eb60f5 : q11EdgeS004G038082P07AtanP3 = N3.frac (60693189299536892999182013623486629649487841492040090740321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanP3_exact : (q11EdgeS004G038082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G038082P07AtanP3 = N3.frac (60693189299536892999182013623486629649487841492040090740321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a3c2b768e0eb60f5
  have hBridge2 : q11EdgeS004G038082P07AtanP2 = N3.frac (1544400639920971592572602763476048265281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_31c5d32bdd676a3b
  have hBridge3 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge10 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1544400639920971592572602763476048265281 : Int) * (39298863086875319841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (60693189299536892999182013623486629649487841492040090740321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P07AtanP2 * (q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (60693189299536892999182013623486629649487841492040090740321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60693189299536892999182013623486629649487841492040090740321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (60693189299536892999182013623486629649487841492040090740321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P07AtanP2 * (q11EdgeS004G038082P07AtanDown ^ 2)) = q11EdgeS004G038082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P07AtanDown ^ 2) 2 q11EdgeS004G038082P07AtanP2 q11EdgeS004G038082P07AtanP3 q11EdgeS004G038082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5c94a4b68d1efa5f : q11EdgeS004G038082P07AtanP4 = N3.frac (2385173336588306553988139397936865825841781003347769067973137093683049350008961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanP4_exact : (q11EdgeS004G038082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G038082P07AtanP4 = N3.frac (2385173336588306553988139397936865825841781003347769067973137093683049350008961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5c94a4b68d1efa5f
  have hBridge2 : q11EdgeS004G038082P07AtanP3 = N3.frac (60693189299536892999182013623486629649487841492040090740321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a3c2b768e0eb60f5
  have hBridge3 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge10 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60693189299536892999182013623486629649487841492040090740321 : Int) * (39298863086875319841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2385173336588306553988139397936865825841781003347769067973137093683049350008961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P07AtanP3 * (q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (2385173336588306553988139397936865825841781003347769067973137093683049350008961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2385173336588306553988139397936865825841781003347769067973137093683049350008961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2385173336588306553988139397936865825841781003347769067973137093683049350008961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P07AtanP3 * (q11EdgeS004G038082P07AtanDown ^ 2)) = q11EdgeS004G038082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P07AtanDown ^ 2) 3 q11EdgeS004G038082P07AtanP3 q11EdgeS004G038082P07AtanP4 q11EdgeS004G038082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_381b7565d83b14d0 : q11EdgeS004G038082P07AtanP5 = N3.frac (93734600393049443159516273442699517055396405471673845684829331858841076438097300073558643091095201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanP5_exact : (q11EdgeS004G038082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G038082P07AtanP5 = N3.frac (93734600393049443159516273442699517055396405471673845684829331858841076438097300073558643091095201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_381b7565d83b14d0
  have hBridge2 : q11EdgeS004G038082P07AtanP4 = N3.frac (2385173336588306553988139397936865825841781003347769067973137093683049350008961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5c94a4b68d1efa5f
  have hBridge3 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge10 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2385173336588306553988139397936865825841781003347769067973137093683049350008961 : Int) * (39298863086875319841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (93734600393049443159516273442699517055396405471673845684829331858841076438097300073558643091095201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P07AtanP4 * (q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (93734600393049443159516273442699517055396405471673845684829331858841076438097300073558643091095201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93734600393049443159516273442699517055396405471673845684829331858841076438097300073558643091095201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (93734600393049443159516273442699517055396405471673845684829331858841076438097300073558643091095201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P07AtanP4 * (q11EdgeS004G038082P07AtanDown ^ 2)) = q11EdgeS004G038082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P07AtanDown ^ 2) 4 q11EdgeS004G038082P07AtanP4 q11EdgeS004G038082P07AtanP5 q11EdgeS004G038082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_662f04c24798da40 : q11EdgeS004G038082P07AtanP6 = N3.frac (3683663227349419608266611864105112509105121479967558082644636900606156688448463355409103018671806769665323485855183041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanP6_exact : (q11EdgeS004G038082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G038082P07AtanP6 = N3.frac (3683663227349419608266611864105112509105121479967558082644636900606156688448463355409103018671806769665323485855183041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_662f04c24798da40
  have hBridge2 : q11EdgeS004G038082P07AtanP5 = N3.frac (93734600393049443159516273442699517055396405471673845684829331858841076438097300073558643091095201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_381b7565d83b14d0
  have hBridge3 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6268880529 : Int) * (6268880529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39298863086875319841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P07AtanDown ^ 2) = (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanDown) := pow_two q11EdgeS004G038082P07AtanDown
  have hBridge10 : (q11EdgeS004G038082P07AtanDown ^ 2) = N3.frac (39298863086875319841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93734600393049443159516273442699517055396405471673845684829331858841076438097300073558643091095201 : Int) * (39298863086875319841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3683663227349419608266611864105112509105121479967558082644636900606156688448463355409103018671806769665323485855183041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P07AtanP5 * (q11EdgeS004G038082P07AtanDown ^ 2)) = N3.frac (3683663227349419608266611864105112509105121479967558082644636900606156688448463355409103018671806769665323485855183041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3683663227349419608266611864105112509105121479967558082644636900606156688448463355409103018671806769665323485855183041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3683663227349419608266611864105112509105121479967558082644636900606156688448463355409103018671806769665323485855183041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P07AtanP5 * (q11EdgeS004G038082P07AtanDown ^ 2)) = q11EdgeS004G038082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P07AtanDown ^ 2) 5 q11EdgeS004G038082P07AtanP5 q11EdgeS004G038082P07AtanP6 q11EdgeS004G038082P07AtanP5_exact hBridge19
def q11EdgeS004G038082P07AtanSeries : QI := ⟨((23911852506364169743156335583261727557420159801119189694133058624689618962520498541153107578885723558216853602121029495422616256252162124999941967231853359 : Rat) / (5005 * 2 ^ 507)), ((23911852508271439212679246567332913199312223857557063192780821459931943100110413986644086630191908574490109546268150597612718892251099318291538067710008529 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G038082P07AtanShifted : QI := ⟨((95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871 : Rat) / (477313995361328125 * 2 ^ 507)), ((19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G038082P07AtanPositive : QI := ⟨((95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871 : Rat) / (477313995361328125 * 2 ^ 507)), ((19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G038082P07AtanValue : QI := ⟨((522323154963 : Rat) / 1099511627776), ((522323154965 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1dd2390bd1ef4b44 : q11EdgeS004G038082P07AtanSeries.lo = N3.frac (23911852506364169743156335583261727557420159801119189694133058624689618962520498541153107578885723558216853602121029495422616256252162124999941967231853359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a22a3eb638e5589 : q11EdgeS004G038082P07AtanSeries.hi = N3.frac (23911852508271439212679246567332913199312223857557063192780821459931943100110413986644086630191908574490109546268150597612718892251099318291538067710008529) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanSeries_exact : atser q11EdgeS004G038082P07AtanRatio = q11EdgeS004G038082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082P07AtanRatio q11EdgeS004G038082P07AtanDown q11EdgeS004G038082P07AtanUp q11EdgeS004G038082P07AtanH0 q11EdgeS004G038082P07AtanP6 q11EdgeS004G038082P07AtanSeries
    q11EdgeS004G038082P07AtanDown_exact q11EdgeS004G038082P07AtanUp_exact q11EdgeS004G038082P07AtanH0_exact q11EdgeS004G038082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P07AtanDown = N3.frac (6268880529) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G038082P07AtanUp = N3.frac (12537761059) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G038082P07AtanH0 = N3.frac (970823355731506433983847651567940706228990366005948769091929013589902956089464133233387641145183201319443875694887038973) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_143af6dfd2fad314
  have hBridge7 : q11EdgeS004G038082P07AtanP6 = N3.frac (3683663227349419608266611864105112509105121479967558082644636900606156688448463355409103018671806769665323485855183041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_662f04c24798da40
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6268880529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6268880529 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G038082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6268880529 : Int) * (970823355731506433983847651567940706228990366005948769091929013589902956089464133233387641145183201319443875694887038973 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (6085975631843681235839566443416639813905426720783275736731910804343919032428783686870645596284278232889348821451973703472303856717 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanH0) = N3.frac (6085975631843681235839566443416639813905426720783275736731910804343919032428783686870645596284278232889348821451973703472303856717) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6268880529 : Int) * (3683663227349419608266611864105112509105121479967558082644636900606156688448463355409103018671806769665323485855183041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (23092444681324076861713370555688933817683431259948288415967537092484843961737691148694132743106812899605334246963963879455908689 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanP6) = N3.frac (23092444681324076861713370555688933817683431259948288415967537092484843961737691148694132743106812899605334246963963879455908689) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23092444681324076861713370555688933817683431259948288415967537092484843961737691148694132743106812899605334246963963879455908689 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (23092444681324076861713370555688933817683431259948288415967537092484843961737691148694132743106812899605334246963963879455908689 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanP6) / (13 : Rat)) = N3.frac (23092444681324076861713370555688933817683431259948288415967537092484843961737691148694132743106812899605334246963963879455908689) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6085975631843681235839566443416639813905426720783275736731910804343919032428783686870645596284278232889348821451973703472303856717 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (23092444681324076861713370555688933817683431259948288415967537092484843961737691148694132743106812899605334246963963879455908689 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (23911852506364169743156335583261727557420159801119189694133058624689618962520498541153107578885723558216853602121029495422616256252162124999941967231853359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanH0) - ((q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanP6) / (13 : Rat))) = N3.frac (23911852506364169743156335583261727557420159801119189694133058624689618962520498541153107578885723558216853602121029495422616256252162124999941967231853359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6085975631843681235839566443416639813905426720783275736731910804343919032428783686870645596284278232889348821451973703472303856717 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (23092444681324076861713370555688933817683431259948288415967537092484843961737691148694132743106812899605334246963963879455908689 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (23911852506364169743156353364444132176959343320414517574612098240931689122702578836156668792215574096239038096603241687668548952359532287252129148281543889 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanH0) + ((q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanP6) / (13 : Rat))) = N3.frac (23911852506364169743156353364444132176959343320414517574612098240931689122702578836156668792215574096239038096603241687668548952359532287252129148281543889) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12537761059 : Int) * 549755813888 - (6268880529 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G038082P07AtanUp - q11EdgeS004G038082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((23911852506364169743156353364444132176959343320414517574612098240931689122702578836156668792215574096239038096603241687668548952359532287252129148281543889 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (23911852508271439212679246567332913199312223857557063192780821459931943100110413986644086630191908574490109546268150597612718892251099318291538067710008529 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanH0) + ((q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P07AtanUp - q11EdgeS004G038082P07AtanDown)) = N3.frac (23911852508271439212679246567332913199312223857557063192780821459931943100110413986644086630191908574490109546268150597612718892251099318291538067710008529) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G038082P07AtanSeries.lo = N3.frac (23911852506364169743156335583261727557420159801119189694133058624689618962520498541153107578885723558216853602121029495422616256252162124999941967231853359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dd2390bd1ef4b44
  have hBridge52 : q11EdgeS004G038082P07AtanSeries.hi = N3.frac (23911852508271439212679246567332913199312223857557063192780821459931943100110413986644086630191908574490109546268150597612718892251099318291538067710008529) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a22a3eb638e5589
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (23911852506364169743156335583261727557420159801119189694133058624689618962520498541153107578885723558216853602121029495422616256252162124999941967231853359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (23911852506364169743156335583261727557420159801119189694133058624689618962520498541153107578885723558216853602121029495422616256252162124999941967231853359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanH0) - ((q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanP6) / (13 : Rat))) = q11EdgeS004G038082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (23911852508271439212679246567332913199312223857557063192780821459931943100110413986644086630191908574490109546268150597612718892251099318291538067710008529 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (23911852508271439212679246567332913199312223857557063192780821459931943100110413986644086630191908574490109546268150597612718892251099318291538067710008529 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanH0) + ((q11EdgeS004G038082P07AtanDown * q11EdgeS004G038082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P07AtanUp - q11EdgeS004G038082P07AtanDown)) = q11EdgeS004G038082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2322b3ce642e62d2 : q11EdgeS004G038082P07AtanShifted.lo = N3.frac (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_705d5ae8fac4b675 : q11EdgeS004G038082P07AtanShifted.hi = N3.frac (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanShifted_exact : atanS q11EdgeS004G038082P07AtanReduced = q11EdgeS004G038082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082P07AtanReduced q11EdgeS004G038082P07AtanRatio q11EdgeS004G038082P07AtanIndex q11EdgeS004G038082P07AtanSeries q11EdgeS004G038082P07AtanShifted
    q11EdgeS004G038082P07AtanIndex_exact q11EdgeS004G038082P07AtanRatio_exact q11EdgeS004G038082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082P07AtanSeries.lo = N3.frac (23911852506364169743156335583261727557420159801119189694133058624689618962520498541153107578885723558216853602121029495422616256252162124999941967231853359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dd2390bd1ef4b44
  have hBridge9 : q11EdgeS004G038082P07AtanSeries.hi = N3.frac (23911852508271439212679246567332913199312223857557063192780821459931943100110413986644086630191908574490109546268150597612718892251099318291538067710008529) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a22a3eb638e5589
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (23911852506364169743156335583261727557420159801119189694133058624689618962520498541153107578885723558216853602121029495422616256252162124999941967231853359 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G038082P07AtanSeries.lo) = N3.frac (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (23911852508271439212679246567332913199312223857557063192780821459931943100110413986644086630191908574490109546268150597612718892251099318291538067710008529 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G038082P07AtanSeries.hi) = N3.frac (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082P07AtanShifted.lo = N3.frac (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2322b3ce642e62d2
  have hBridge21 : q11EdgeS004G038082P07AtanShifted.hi = N3.frac (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_705d5ae8fac4b675
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G038082P07AtanSeries.lo) = q11EdgeS004G038082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G038082P07AtanSeries.hi) = q11EdgeS004G038082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c5c83f701c9325e2 : q11EdgeS004G038082P07AtanPositive.lo = N3.frac (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_abca6e0cb7c30418 : q11EdgeS004G038082P07AtanPositive.hi = N3.frac (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G038082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P07AtanPositive_exact : atanP q11EdgeS004G038082P07AtanMagnitude = q11EdgeS004G038082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082P07AtanMagnitude q11EdgeS004G038082P07AtanReduced q11EdgeS004G038082P07AtanShifted q11EdgeS004G038082P07AtanPositive
    q11EdgeS004G038082P07AtanReduced_exact q11EdgeS004G038082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P07AtanMagnitude = N3.frac (18900407113468884107) (36747232971250000000) := rfl
  have hInt5 : 0 < (36747232971250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36747232971249999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (18900407113468884107 : Int) * 1 ≤ (1 : Int) * 36747232971250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17846825857781115893 rfl
  have hBridge8 : q11EdgeS004G038082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P07AtanShifted.lo = N3.frac (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2322b3ce642e62d2
  have hBridge10 : q11EdgeS004G038082P07AtanShifted.hi = N3.frac (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_705d5ae8fac4b675
  have hBridge11 : q11EdgeS004G038082P07AtanPositive.lo = N3.frac (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5c83f701c9325e2
  have hBridge12 : q11EdgeS004G038082P07AtanPositive.hi = N3.frac (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abca6e0cb7c30418
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G038082P07AtanShifted.lo = q11EdgeS004G038082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G038082P07AtanShifted.hi = q11EdgeS004G038082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G038082P07AtanValue_exact : atanI q11EdgeS004G038082P07AtanArgument = q11EdgeS004G038082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082P07AtanArgument q11EdgeS004G038082P07AtanMagnitude q11EdgeS004G038082P07AtanPositive q11EdgeS004G038082P07AtanValue
    q11EdgeS004G038082P07AtanMagnitude_exact q11EdgeS004G038082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P07AtanArgument = N3.frac (18900407113468884107) (36747232971250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36747232971250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36747232971249999999 rfl
  have hInt7 : (0 : Int) * 36747232971250000000 ≤ (18900407113468884107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18900407113468884107 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P07AtanPositive.lo = N3.frac (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5c83f701c9325e2
  have hBridge10 : q11EdgeS004G038082P07AtanPositive.hi = N3.frac (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abca6e0cb7c30418
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (522323154963 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2815258255417893656895520503317172670935788180170707138988331907368443239247103398129740479498388983062528352356864193411512960301418503320087948570113274799156044496896 rfl
  have hInt13 : (95006085079749279068326816206887610302573043822752328683893964067113097572306396314628486859111358064744434780512932807993860119476893606818528912328440486784349662479871 : Int) * 1099511627776 < ((522323154963 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 197176440872025832654335124426152233540542403231518004669652699554071371836502361289257549707161160657320624163004929695762466153616506206542085886693886725200843955503103 rfl
  have hBridge14 : (rdn q11EdgeS004G038082P07AtanPositive.lo) = N3.frac (522323154963) 1099511627776 := root129_rdn_cert (522323154963 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((522323154965 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 563051695062591359662264305481861771994549695172840627448637361880079901048768586315918983360646448269650765407346383050321066064290515712608240340496909804030711037951 rfl
  have hInt17 : (19001217015986234091856357045224143954769241979573764126585994816818069213182678402855432292450530808717504092029687474483050258020867332149818396977401338709059652419277 : Int) * 1099511627776 ≤ (522323154965 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39435288130426153902583864680412019470301088587164901734279568930407883114101124351161539053971263479806979737665012394784474756719294426259826526712303090195969288962048 rfl
  have hBridge18 : (rup q11EdgeS004G038082P07AtanPositive.hi) = N3.frac (522323154965) 1099511627776 := root129_rup_cert (522323154965 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082P07AtanValue.lo = N3.frac (522323154963) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G038082P07AtanValue.hi = N3.frac (522323154965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (522323154963 : Int) * 1099511627776 = (522323154963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082P07AtanPositive.lo) = q11EdgeS004G038082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (522323154965 : Int) * 1099511627776 = (522323154965 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082P07AtanPositive.hi) = q11EdgeS004G038082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082P07 : EV := ⟨⟨((11943748021 : Rat) / 274877906944), ((11943748125 : Rat) / 274877906944)⟩, ⟨((346420599543 : Rat) / 2199023255552), ((86605150271 : Rat) / 549755813888)⟩, ⟨((522323154963 : Rat) / 1099511627776), ((522323154965 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G038082P07AtU_exact : edge q11EdgeS004G038082P07U q11EdgeS004G038082Y = q11EdgeS004G038082P07 := by
  refine q11Edge082_exact q11EdgeS004G038082P07U q11EdgeS004G038082Y q11EdgeS004G038082P07LogArgument q11EdgeS004G038082P07AtanArgument q11EdgeS004G038082P07LogValue q11EdgeS004G038082P07AtanValue q11EdgeS004G038082P07
    q11EdgeS004G038082P07LogArgument_exact q11EdgeS004G038082P07AtanArgument_exact q11EdgeS004G038082P07LogValue_exact q11EdgeS004G038082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P07U = N3.frac (18900407113468884107) (35300025789312355625) := rfl
  have hBridge5 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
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
  have hInt17 : 0 < (35300025789312355625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35300025789312355624 rfl
  have hInt18 : (0 : Int) * 35300025789312355625 ≤ (18900407113468884107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18900407113468884107 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082P07LogValue.lo = N3.frac (346420599543) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G038082P07LogValue.hi = N3.frac (86605150271) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (346420599543 : Int) * (2199023255552 : Int) = (346420599543 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.lo) = N3.frac (346420599543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (86605150271 : Int) * (549755813888 : Int) = (86605150271 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.hi) = N3.frac (86605150271) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082P07AtanValue.lo = N3.frac (522323154963) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G038082P07AtanValue.hi = N3.frac (522323154965) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((346420599543 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1852602656009 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1852602656009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (35300025789312355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77625577632283214713905479680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18900407113468884107 : Int) * (-1852602656009 : Int) * (77625577632283214713905479680000 : Int) = (-35014944418063851734005608148963 : Int) * 35300025789312355625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.lo) - (1 : Rat))) = N3.frac (-35014944418063851734005608148963) (77625577632283214713905479680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (522323154963 : Int) * (485159860201770091961909248 : Int) = (239924133271295958422671875 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082P07AtanValue.lo) = N3.frac (239924133271295958422671875) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (77625577632283214713905479680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (77625577632283214713905479680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-35014944418063851734005608148963 : Int) * 485159860201770091961909248 + (239924133271295958422671875 : Int) * 77625577632283214713905479680000) * (77625577632283214713905479680000 : Int) = (3372916905343501613621891851037 : Int) * 77625577632283214713905479680000 * 485159860201770091961909248 := rfl
  have hBridge57 : ((q11EdgeS004G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P07AtanValue.lo)) = N3.frac (3372916905343501613621891851037) (77625577632283214713905479680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((86605150271 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-463150663617 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.hi) - (1 : Rat)) = N3.frac (-463150663617) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (35300025789312355625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (19406394408070803678476369920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (18900407113468884107 : Int) * (-463150663617 : Int) * (19406394408070803678476369920000 : Int) = (-8753736097234581093037514435019 : Int) * 35300025789312355625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.hi) - (1 : Rat))) = N3.frac (-8753736097234581093037514435019) (19406394408070803678476369920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (522323154965 : Int) * (485159860201770091961909248 : Int) = (239924133272214639246953125 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082P07AtanValue.hi) = N3.frac (239924133272214639246953125) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (19406394408070803678476369920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (19406394408070803678476369920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8753736097234581093037514435019 : Int) * 485159860201770091961909248 + (239924133272214639246953125 : Int) * 19406394408070803678476369920000) * (19406394408070803678476369920000 : Int) = (843229233654004476840610564981 : Int) * 19406394408070803678476369920000 * 485159860201770091961909248 := rfl
  have hBridge77 : ((q11EdgeS004G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P07AtanValue.hi)) = N3.frac (843229233654004476840610564981) (19406394408070803678476369920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (77625577632283214713905479680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (47774992084 : Int) * 77625577632283214713905479680000 ≤ (3372916905343501613621891851037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49163925814182307686098730483712 rfl
  have hInt80 : (3372916905343501613621891851037 : Int) * 1099511627776 < ((47774992084 : Int)+1) * 77625577632283214713905479680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28461651818100907027806749196287 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P07AtanValue.lo))) = N3.frac (47774992084) 1099511627776 := root129_rdn_cert (47774992084 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (19406394408070803678476369920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((47774992500 : Int)-1) * 19406394408070803678476369920000 < (843229233654004476840610564981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5005311911700835327213102432255 rfl
  have hInt84 : (843229233654004476840610564981 : Int) * 1099511627776 ≤ (47774992500 : Int) * 19406394408070803678476369920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14401082496369968351263267487744 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P07AtanValue.hi))) = N3.frac (47774992500) 1099511627776 := root129_rup_cert (47774992500 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082P07.g.lo = N3.frac (11943748021) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (47774992084 : Int) * 274877906944 = (11943748021 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P07AtanValue.lo))) = q11EdgeS004G038082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082P07.g.hi = N3.frac (11943748125) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (47774992500 : Int) * 274877906944 = (11943748125 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P07AtanValue.hi))) = q11EdgeS004G038082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082P07.l.lo = N3.frac (346420599543) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (346420599543 : Int) * 2199023255552 = (346420599543 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.lo) = q11EdgeS004G038082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082P07.l.hi = N3.frac (86605150271) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (86605150271 : Int) * 549755813888 = (86605150271 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P07LogValue.hi) = q11EdgeS004G038082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082P07.a.lo = N3.frac (522323154963) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (522323154963 : Int) * 1099511627776 = (522323154963 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G038082P07AtanValue.lo = q11EdgeS004G038082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082P07.a.hi = N3.frac (522323154965) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (522323154965 : Int) * 1099511627776 = (522323154965 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G038082P07AtanValue.hi = q11EdgeS004G038082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082P07_exact : edge (q11EdgeS004G038082X - pinnedEdge 7) q11EdgeS004G038082Y = q11EdgeS004G038082P07 := by
  rw [q11EdgeS004G038082P07U_exact]
  exact q11EdgeS004G038082P07AtU_exact

end Li2Lean.P0.Q11Data
end
