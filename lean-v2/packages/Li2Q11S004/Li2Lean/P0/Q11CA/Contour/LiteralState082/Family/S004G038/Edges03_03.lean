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
def q11EdgeS004G038082P03U : Rat := ((73100840016250123839 : Rat) / 70600051578624711250)
def q11EdgeS004G038082P03LogArgument : Rat := ((10745169335254687819040166044782836097921 : Rat) / 4984367282904469583027103969145876562500)
def q11EdgeS004G038082P03AtanArgument : Rat := ((73100840016250123839 : Rat) / 73494465942500000000)
theorem q11EdgeS004G038082P03U_exact : q11EdgeS004G038082X - pinnedEdge 3 = q11EdgeS004G038082P03U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70600051578624711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 32 - (20 : Int) * 282400206314498845000) * (70600051578624711250 : Int) = (73100840016250123839 : Int) * 282400206314498845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G038082X - pinnedEdge 3) = N3.frac (73100840016250123839) (70600051578624711250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082P03U = N3.frac (73100840016250123839) (70600051578624711250) := rfl
  have hInt9 : (70600051578624711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (70600051578624711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73100840016250123839 : Int) * 70600051578624711250 = (73100840016250123839 : Int) * 70600051578624711250 := rfl
  have hBridge12 : (q11EdgeS004G038082X - pinnedEdge 3) = q11EdgeS004G038082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082P03LogArgument_exact : q11EdgeS004G038082P03U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082P03LogArgument := by
  have hBridge1 : q11EdgeS004G038082P03U = N3.frac (73100840016250123839) (70600051578624711250) := rfl
  have hInt2 : (70600051578624711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70600051578624711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4984367282904469583027103969145876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73100840016250123839 : Int) * (73100840016250123839 : Int) * (4984367282904469583027103969145876562500 : Int) = (5343732811081395405733916044782836097921 : Int) * 70600051578624711250 * 70600051578624711250 := rfl
  have hBridge6 : (q11EdgeS004G038082P03U * q11EdgeS004G038082P03U) = N3.frac (5343732811081395405733916044782836097921) (4984367282904469583027103969145876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03U ^ 2) = (q11EdgeS004G038082P03U * q11EdgeS004G038082P03U) := pow_two q11EdgeS004G038082P03U
  have hBridge8 : (q11EdgeS004G038082P03U ^ 2) = N3.frac (5343732811081395405733916044782836097921) (4984367282904469583027103969145876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt10 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58795572754000000 : Int) * (58795572754000000 : Int) * (3189995061058860533137346540253361 : Int) = (3456919375470907144516000000000000 : Int) * 56480041262899769 * 56480041262899769 := rfl
  have hBridge14 : (q11EdgeS004G038082Y * q11EdgeS004G038082Y) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G038082Y ^ 2) = (q11EdgeS004G038082Y * q11EdgeS004G038082Y) := pow_two q11EdgeS004G038082Y
  have hBridge16 : (q11EdgeS004G038082Y ^ 2) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := hBridge15.trans hBridge14
  have hInt17 : (4984367282904469583027103969145876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4984367282904469583027103969145876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5343732811081395405733916044782836097921 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 4984367282904469583027103969145876562500) * (4984367282904469583027103969145876562500 : Int) = (10745169335254687819040166044782836097921 : Int) * 4984367282904469583027103969145876562500 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082P03U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (10745169335254687819040166044782836097921) (4984367282904469583027103969145876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082P03LogArgument = N3.frac (10745169335254687819040166044782836097921) (4984367282904469583027103969145876562500) := rfl
  have hInt23 : (4984367282904469583027103969145876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4984367282904469583027103969145876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10745169335254687819040166044782836097921 : Int) * 4984367282904469583027103969145876562500 = (10745169335254687819040166044782836097921 : Int) * 4984367282904469583027103969145876562500 := rfl
  have hBridge26 : ((q11EdgeS004G038082P03U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082P03AtanArgument_exact : q11EdgeS004G038082P03U / q11EdgeS004G038082Y = q11EdgeS004G038082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G038082P03U = N3.frac (73100840016250123839) (70600051578624711250) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (70600051578624711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73100840016250123839 : Int) * 56480041262899769 * (73494465942500000000 : Int) = (73100840016250123839 : Int) * 70600051578624711250 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082P03U / q11EdgeS004G038082Y) = N3.frac (73100840016250123839) (73494465942500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082P03AtanArgument = N3.frac (73100840016250123839) (73494465942500000000) := rfl
  have hInt10 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73100840016250123839 : Int) * 73494465942500000000 = (73100840016250123839 : Int) * 73494465942500000000 := rfl
  have hBridge13 : (q11EdgeS004G038082P03U / q11EdgeS004G038082Y) = q11EdgeS004G038082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082P03LogK : Int := 1
def q11EdgeS004G038082P03LogDown : Rat := ((1185149283345 : Rat) / 1099511627776)
def q11EdgeS004G038082P03LogUp : Rat := ((592574641673 : Rat) / 549755813888)
def q11EdgeS004G038082P03LogY : Rat := ((85637655569 : Rat) / 2284660911121)
theorem q11EdgeS004G038082P03LogK_exact : logRed q11EdgeS004G038082P03LogArgument = q11EdgeS004G038082P03LogK := by
  have hBridge1 : q11EdgeS004G038082P03LogArgument = N3.frac (10745169335254687819040166044782836097921) (4984367282904469583027103969145876562500) := rfl
  have hInt2 : (4984367282904469583027103969145876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1089493418044010108795109902095508275481 : Int) * 10745169335254687819040166044782836097921 + (-2348701570745120037004634741106819944134 : Int) * 4984367282904469583027103969145876562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082P03LogArgument.num = (10745169335254687819040166044782836097921 : Int) ∧ q11EdgeS004G038082P03LogArgument.den = (4984367282904469583027103969145876562500 : Nat) := N3.canonical hInt2 (1089493418044010108795109902095508275481) (-2348701570745120037004634741106819944134) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 10745169335254687819040166044782836097921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (10745169335254687819040166044782836097921 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 10745169335254687819040166044782836097921 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 4984367282904469583027103969145876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (4984367282904469583027103969145876562500 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 4984367282904469583027103969145876562500 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (4984367282904469583027103969145876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9968734565808939166054207938291753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10745169335254687819040166044782836097921 : Int) * 1 * (9968734565808939166054207938291753125000 : Int) = (10745169335254687819040166044782836097921 : Int) * 4984367282904469583027103969145876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082P03LogArgument / pow2z (1 : Int)) = N3.frac (10745169335254687819040166044782836097921) (9968734565808939166054207938291753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (9968734565808939166054207938291753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9968734565808939166054207938291753124999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (10745169335254687819040166044782836097921 : Int) * 3 ≤ (4 : Int) * 9968734565808939166054207938291753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7639430257471693207096333618818504206237 rfl
  have hBridge42 : (q11EdgeS004G038082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (9968734565808939166054207938291753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9968734565808939166054207938291753124999 rfl
  have hInt45 : (2 : Int) * 9968734565808939166054207938291753125000 ≤ (10745169335254687819040166044782836097921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12298038874146185125012082257765002043763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G038082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 131 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G038082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10745169335254687819040166044782836097921 : Int) - (Nat.log2 4984367282904469583027103969145876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G038082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G038082P03LogDown_exact : rdn (q11EdgeS004G038082P03LogArgument / pow2z q11EdgeS004G038082P03LogK) = q11EdgeS004G038082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G038082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P03LogArgument = N3.frac (10745169335254687819040166044782836097921) (4984367282904469583027103969145876562500) := rfl
  have hInt10 : (4984367282904469583027103969145876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9968734565808939166054207938291753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10745169335254687819040166044782836097921 : Int) * 1 * (9968734565808939166054207938291753125000 : Int) = (10745169335254687819040166044782836097921 : Int) * 4984367282904469583027103969145876562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P03LogArgument / pow2z q11EdgeS004G038082P03LogK) = N3.frac (10745169335254687819040166044782836097921) (9968734565808939166054207938291753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9968734565808939166054207938291753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1185149283345 : Int) * 9968734565808939166054207938291753125000 ≤ (10745169335254687819040166044782836097921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9647674603725804336418630833516636328696 rfl
  have hInt18 : (10745169335254687819040166044782836097921 : Int) * 1099511627776 < ((1185149283345 : Int)+1) * 9968734565808939166054207938291753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321059962083134829635577104775116796303 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082P03LogArgument / pow2z q11EdgeS004G038082P03LogK)) = N3.frac (1185149283345) 1099511627776 := root129_rdn_cert (1185149283345 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P03LogDown = N3.frac (1185149283345) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1185149283345 : Int) * 1099511627776 = (1185149283345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082P03LogArgument / pow2z q11EdgeS004G038082P03LogK)) = q11EdgeS004G038082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P03LogUp_exact : rup (q11EdgeS004G038082P03LogArgument / pow2z q11EdgeS004G038082P03LogK) = q11EdgeS004G038082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G038082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P03LogArgument = N3.frac (10745169335254687819040166044782836097921) (4984367282904469583027103969145876562500) := rfl
  have hInt10 : (4984367282904469583027103969145876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9968734565808939166054207938291753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10745169335254687819040166044782836097921 : Int) * 1 * (9968734565808939166054207938291753125000 : Int) = (10745169335254687819040166044782836097921 : Int) * 4984367282904469583027103969145876562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P03LogArgument / pow2z q11EdgeS004G038082P03LogK) = N3.frac (10745169335254687819040166044782836097921) (9968734565808939166054207938291753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (9968734565808939166054207938291753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1185149283346 : Int)-1) * 9968734565808939166054207938291753125000 < (10745169335254687819040166044782836097921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9647674603725804336418630833516636328695 rfl
  have hInt18 : (10745169335254687819040166044782836097921 : Int) * 1099511627776 ≤ (1185149283346 : Int) * 9968734565808939166054207938291753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321059962083134829635577104775116796304 rfl
  have hBridge19 : (rup (q11EdgeS004G038082P03LogArgument / pow2z q11EdgeS004G038082P03LogK)) = N3.frac (1185149283346) 1099511627776 := root129_rup_cert (1185149283346 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P03LogUp = N3.frac (592574641673) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1185149283346 : Int) * 549755813888 = (592574641673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082P03LogArgument / pow2z q11EdgeS004G038082P03LogK)) = q11EdgeS004G038082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P03LogY_exact : logCoordinate q11EdgeS004G038082P03LogDown = q11EdgeS004G038082P03LogY := by
  have hBridge1 : q11EdgeS004G038082P03LogDown = N3.frac (1185149283345) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1185149283345 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (85637655569 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082P03LogDown - (1 : Rat)) = N3.frac (85637655569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1185149283345 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2284660911121 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082P03LogDown + (1 : Rat)) = N3.frac (2284660911121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85637655569 : Int) * 1099511627776 * (2284660911121 : Int) = (85637655569 : Int) * 1099511627776 * (2284660911121 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082P03LogDown - (1 : Rat)) / (q11EdgeS004G038082P03LogDown + (1 : Rat))) = N3.frac (85637655569) (2284660911121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082P03LogDown = ((q11EdgeS004G038082P03LogDown - (1 : Rat)) / (q11EdgeS004G038082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082P03LogDown = N3.frac (85637655569) (2284660911121) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt23 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85637655569 : Int) * 2284660911121 = (85637655569 : Int) * 2284660911121 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082P03LogDown = q11EdgeS004G038082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082P03LogH0 : Rat := ((13431492533037924116115277376732700166232206708699822957207462553209633543070577466392030838521020871729150203651140924594952428 : Rat) / 13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465)
def q11EdgeS004G038082P03LogH1 : Rat := ((858069225425711834122274393222729546905251273058897381587149488426570024374517032907901747086024470883 : Rat) / 2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865)
def q11EdgeS004G038082P03LogH2 : Rat := ((98650628273040226714099388914559530463816852311246661728631113129639140420448 : Rat) / 492758071340990127678103128244432849172215507632851151219539478979709014028265)
def q11EdgeS004G038082P03LogH3 : Rat := ((2700207154287645685178292030273858345911301808121519 : Rat) / 18880793388092963092484125868665962540901033129516533)
def q11EdgeS004G038082P03LogH4 : Rat := ((57482434539308808566666900 : Rat) / 516747872401619548286187459)
def q11EdgeS004G038082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P03LogP1 : Rat := ((7333808051354676713761 : Rat) / 5219675478804237861476641)
def q11EdgeS004G038082P03LogP2 : Rat := ((53784740534114680478891084150906302326765121 : Rat) / 27245012104030249772704366332851316797836988642881)
def q11EdgeS004G038082P03LogP3 : Rat := ((394446963169112478876511815281794766406756035494870172109995530081 : Rat) / 142210121599131349979250542061885382156483551986392828634787728421272442721)
def q11EdgeS004G038082P03LogP4 : Rat := ((2892798314322038724758956801817149031578367381824317506317814100099364172160528302144641 : Rat) / 742290684548754817662948334153117103805257142005329846867725070085166919955850209532625778151980161)
def q11EdgeS004G038082P03LogP5 : Rat := ((21215227568520204406068111463083108982975348913993169753336830866207501526447984514829207153866985158377104801 : Rat) / 3874516484283947289925175187904672876253182694595514800913140954036296327472589258002323848016156168770441299121213596919201)
def q11EdgeS004G038082P03LogP6 : Rat := ((155588406753335176425082505654800524522316806563285930544918791997531208667011765974104730689797930703118175462930304501800175866561 : Rat) / 20223718685239724909843508679831817877178418843074820264266280182155707160337822559402470095314757783030790032117624964309547721217926772118225883841)
theorem q11EdgeS004G038082P03LogH6_exact : hsum (q11EdgeS004G038082P03LogY ^ 2) 6 0 = q11EdgeS004G038082P03LogH6 := by
  have hBridge1 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt2 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge6 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge8 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082P03LogH5_exact : hsum (q11EdgeS004G038082P03LogY ^ 2) 5 1 = q11EdgeS004G038082P03LogH5 := by
  have hBridge1 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt2 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge6 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge8 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7333808051354676713761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5219675478804237861476641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH6)) = q11EdgeS004G038082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P03LogY ^ 2) 5 0 q11EdgeS004G038082P03LogH6 q11EdgeS004G038082P03LogH5 q11EdgeS004G038082P03LogH6_exact hBridge32
theorem q11EdgeS004G038082P03LogH4_exact : hsum (q11EdgeS004G038082P03LogY ^ 2) 4 2 = q11EdgeS004G038082P03LogH4 := by
  have hBridge1 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt2 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge6 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge8 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P03LogH4 = N3.frac (57482434539308808566666900) (516747872401619548286187459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57416430266846616476243051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7333808051354676713761 : Int) * (1 : Int) * (57416430266846616476243051 : Int) = (7333808051354676713761 : Int) * 5219675478804237861476641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH5) = N3.frac (7333808051354676713761) (57416430266846616476243051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57416430266846616476243051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (516747872401619548286187459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57416430266846616476243051 + (7333808051354676713761 : Int) * 9) * (516747872401619548286187459 : Int) = (57482434539308808566666900 : Int) * 9 * 57416430266846616476243051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH5)) = N3.frac (57482434539308808566666900) (516747872401619548286187459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (516747872401619548286187459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (516747872401619548286187459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57482434539308808566666900 : Int) * 516747872401619548286187459 = (57482434539308808566666900 : Int) * 516747872401619548286187459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH5)) = q11EdgeS004G038082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P03LogY ^ 2) 4 1 q11EdgeS004G038082P03LogH5 q11EdgeS004G038082P03LogH4 q11EdgeS004G038082P03LogH5_exact hBridge32
theorem q11EdgeS004G038082P03LogH3_exact : hsum (q11EdgeS004G038082P03LogY ^ 2) 3 3 = q11EdgeS004G038082P03LogH3 := by
  have hBridge1 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt2 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge6 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge8 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P03LogH3 = N3.frac (2700207154287645685178292030273858345911301808121519) (18880793388092963092484125868665962540901033129516533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P03LogH4 = N3.frac (57482434539308808566666900) (516747872401619548286187459) := rfl
  have hInt19 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (516747872401619548286187459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2697256198298994727497732266952280362985861875645219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7333808051354676713761 : Int) * (57482434539308808566666900 : Int) * (2697256198298994727497732266952280362985861875645219 : Int) = (421565141235851097222823331653997560777133210900 : Int) * 5219675478804237861476641 * 516747872401619548286187459 := rfl
  have hBridge23 : ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH4) = N3.frac (421565141235851097222823331653997560777133210900) (2697256198298994727497732266952280362985861875645219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2697256198298994727497732266952280362985861875645219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18880793388092963092484125868665962540901033129516533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2697256198298994727497732266952280362985861875645219 + (421565141235851097222823331653997560777133210900 : Int) * 7) * (18880793388092963092484125868665962540901033129516533 : Int) = (2700207154287645685178292030273858345911301808121519 : Int) * 7 * 2697256198298994727497732266952280362985861875645219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH4)) = N3.frac (2700207154287645685178292030273858345911301808121519) (18880793388092963092484125868665962540901033129516533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18880793388092963092484125868665962540901033129516533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18880793388092963092484125868665962540901033129516533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2700207154287645685178292030273858345911301808121519 : Int) * 18880793388092963092484125868665962540901033129516533 = (2700207154287645685178292030273858345911301808121519 : Int) * 18880793388092963092484125868665962540901033129516533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH4)) = q11EdgeS004G038082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P03LogY ^ 2) 3 2 q11EdgeS004G038082P03LogH4 q11EdgeS004G038082P03LogH3 q11EdgeS004G038082P03LogH4_exact hBridge32
theorem q11EdgeS004G038082P03LogH2_exact : hsum (q11EdgeS004G038082P03LogY ^ 2) 2 4 = q11EdgeS004G038082P03LogH2 := by
  have hBridge1 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt2 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge6 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge8 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P03LogH2 = N3.frac (98650628273040226714099388914559530463816852311246661728631113129639140420448) (492758071340990127678103128244432849172215507632851151219539478979709014028265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P03LogH3 = N3.frac (2700207154287645685178292030273858345911301808121519) (18880793388092963092484125868665962540901033129516533) := rfl
  have hInt19 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18880793388092963092484125868665962540901033129516533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98551614268198025535620625648886569834443101526570230243907895795941802805653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7333808051354676713761 : Int) * (2700207154287645685178292030273858345911301808121519 : Int) * (98551614268198025535620625648886569834443101526570230243907895795941802805653 : Int) = (19802800968440235695752653134592125874750156935286296944643466739467522959 : Int) * 5219675478804237861476641 * 18880793388092963092484125868665962540901033129516533 := rfl
  have hBridge23 : ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH3) = N3.frac (19802800968440235695752653134592125874750156935286296944643466739467522959) (98551614268198025535620625648886569834443101526570230243907895795941802805653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98551614268198025535620625648886569834443101526570230243907895795941802805653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (492758071340990127678103128244432849172215507632851151219539478979709014028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98551614268198025535620625648886569834443101526570230243907895795941802805653 + (19802800968440235695752653134592125874750156935286296944643466739467522959 : Int) * 5) * (492758071340990127678103128244432849172215507632851151219539478979709014028265 : Int) = (98650628273040226714099388914559530463816852311246661728631113129639140420448 : Int) * 5 * 98551614268198025535620625648886569834443101526570230243907895795941802805653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH3)) = N3.frac (98650628273040226714099388914559530463816852311246661728631113129639140420448) (492758071340990127678103128244432849172215507632851151219539478979709014028265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492758071340990127678103128244432849172215507632851151219539478979709014028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492758071340990127678103128244432849172215507632851151219539478979709014028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98650628273040226714099388914559530463816852311246661728631113129639140420448 : Int) * 492758071340990127678103128244432849172215507632851151219539478979709014028265 = (98650628273040226714099388914559530463816852311246661728631113129639140420448 : Int) * 492758071340990127678103128244432849172215507632851151219539478979709014028265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH3)) = q11EdgeS004G038082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P03LogY ^ 2) 2 3 q11EdgeS004G038082P03LogH3 q11EdgeS004G038082P03LogH2 q11EdgeS004G038082P03LogH3_exact hBridge32
theorem q11EdgeS004G038082P03LogH1_exact : hsum (q11EdgeS004G038082P03LogY ^ 2) 1 5 = q11EdgeS004G038082P03LogH1 := by
  have hBridge1 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt2 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge6 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge8 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P03LogH1 = N3.frac (858069225425711834122274393222729546905251273058897381587149488426570024374517032907901747086024470883) (2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P03LogH2 = N3.frac (98650628273040226714099388914559530463816852311246661728631113129639140420448) (492758071340990127678103128244432849172215507632851151219539478979709014028265) := rfl
  have hInt19 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (492758071340990127678103128244432849172215507632851151219539478979709014028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7333808051354676713761 : Int) * (98650628273040226714099388914559530463816852311246661728631113129639140420448 : Int) * (2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 : Int) = (723484771900019721569067275879292010179274042741408454927032478202231825510040897718973320487384928 : Int) * 5219675478804237861476641 * 492758071340990127678103128244432849172215507632851151219539478979709014028265 := rfl
  have hBridge23 : ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH2) = N3.frac (723484771900019721569067275879292010179274042741408454927032478202231825510040897718973320487384928) (2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 + (723484771900019721569067275879292010179274042741408454927032478202231825510040897718973320487384928 : Int) * 3) * (2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 : Int) = (858069225425711834122274393222729546905251273058897381587149488426570024374517032907901747086024470883 : Int) * 3 * 2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH2)) = N3.frac (858069225425711834122274393222729546905251273058897381587149488426570024374517032907901747086024470883) (2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (858069225425711834122274393222729546905251273058897381587149488426570024374517032907901747086024470883 : Int) * 2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 = (858069225425711834122274393222729546905251273058897381587149488426570024374517032907901747086024470883 : Int) * 2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH2)) = q11EdgeS004G038082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P03LogY ^ 2) 1 4 q11EdgeS004G038082P03LogH2 q11EdgeS004G038082P03LogH1 q11EdgeS004G038082P03LogH2_exact hBridge32
theorem q11EdgeS004G038082P03LogH0_exact : hsum (q11EdgeS004G038082P03LogY ^ 2) 0 6 = q11EdgeS004G038082P03LogH0 := by
  have hBridge1 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt2 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge6 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge8 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P03LogH0 = N3.frac (13431492533037924116115277376732700166232206708699822957207462553209633543070577466392030838521020871729150203651140924594952428) (13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P03LogH1 = N3.frac (858069225425711834122274393222729546905251273058897381587149488426570024374517032907901747086024470883) (2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865) := rfl
  have hInt19 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7333808051354676713761 : Int) * (858069225425711834122274393222729546905251273058897381587149488426570024374517032907901747086024470883 : Int) * (13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 : Int) = (6292914994046756524545350643008650014928671926364172043429147473866768378055687413978705145039746939571102196135811269920963 : Int) * 5219675478804237861476641 * 2572037221961435443202115977840550764685215997048467919396667367845103377647020976030548321296611257865 := rfl
  have hBridge23 : ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH1) = N3.frac (6292914994046756524545350643008650014928671926364172043429147473866768378055687413978705145039746939571102196135811269920963) (13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 + (6292914994046756524545350643008650014928671926364172043429147473866768378055687413978705145039746939571102196135811269920963 : Int) * 1) * (13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 : Int) = (13431492533037924116115277376732700166232206708699822957207462553209633543070577466392030838521020871729150203651140924594952428 : Int) * 1 * 13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH1)) = N3.frac (13431492533037924116115277376732700166232206708699822957207462553209633543070577466392030838521020871729150203651140924594952428) (13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13431492533037924116115277376732700166232206708699822957207462553209633543070577466392030838521020871729150203651140924594952428 : Int) * 13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 = (13431492533037924116115277376732700166232206708699822957207462553209633543070577466392030838521020871729150203651140924594952428 : Int) * 13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P03LogY ^ 2) * q11EdgeS004G038082P03LogH1)) = q11EdgeS004G038082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P03LogY ^ 2) 0 5 q11EdgeS004G038082P03LogH1 q11EdgeS004G038082P03LogH0 q11EdgeS004G038082P03LogH1_exact hBridge32
theorem q11EdgeS004G038082P03LogP0_exact : (q11EdgeS004G038082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P03LogP0 := by
  have hBridge1 : q11EdgeS004G038082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082P03LogP1_exact : (q11EdgeS004G038082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P03LogP1 := by
  have hBridge1 : q11EdgeS004G038082P03LogP1 = N3.frac (7333808051354676713761) (5219675478804237861476641) := rfl
  have hBridge2 : q11EdgeS004G038082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt4 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge8 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge10 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7333808051354676713761 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 1 * 5219675478804237861476641 := rfl
  have hBridge15 : (q11EdgeS004G038082P03LogP0 * (q11EdgeS004G038082P03LogY ^ 2)) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7333808051354676713761 : Int) * 5219675478804237861476641 = (7333808051354676713761 : Int) * 5219675478804237861476641 := rfl
  have hBridge19 : (q11EdgeS004G038082P03LogP0 * (q11EdgeS004G038082P03LogY ^ 2)) = q11EdgeS004G038082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P03LogY ^ 2) 0 q11EdgeS004G038082P03LogP0 q11EdgeS004G038082P03LogP1 q11EdgeS004G038082P03LogP0_exact hBridge19
theorem q11EdgeS004G038082P03LogP2_exact : (q11EdgeS004G038082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P03LogP2 := by
  have hBridge1 : q11EdgeS004G038082P03LogP2 = N3.frac (53784740534114680478891084150906302326765121) (27245012104030249772704366332851316797836988642881) := rfl
  have hBridge2 : q11EdgeS004G038082P03LogP1 = N3.frac (7333808051354676713761) (5219675478804237861476641) := rfl
  have hBridge3 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt4 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge8 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge10 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge9.trans hBridge8
  have hInt11 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27245012104030249772704366332851316797836988642881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7333808051354676713761 : Int) * (7333808051354676713761 : Int) * (27245012104030249772704366332851316797836988642881 : Int) = (53784740534114680478891084150906302326765121 : Int) * 5219675478804237861476641 * 5219675478804237861476641 := rfl
  have hBridge15 : (q11EdgeS004G038082P03LogP1 * (q11EdgeS004G038082P03LogY ^ 2)) = N3.frac (53784740534114680478891084150906302326765121) (27245012104030249772704366332851316797836988642881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27245012104030249772704366332851316797836988642881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27245012104030249772704366332851316797836988642881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53784740534114680478891084150906302326765121 : Int) * 27245012104030249772704366332851316797836988642881 = (53784740534114680478891084150906302326765121 : Int) * 27245012104030249772704366332851316797836988642881 := rfl
  have hBridge19 : (q11EdgeS004G038082P03LogP1 * (q11EdgeS004G038082P03LogY ^ 2)) = q11EdgeS004G038082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P03LogY ^ 2) 1 q11EdgeS004G038082P03LogP1 q11EdgeS004G038082P03LogP2 q11EdgeS004G038082P03LogP1_exact hBridge19
theorem q11EdgeS004G038082P03LogP3_exact : (q11EdgeS004G038082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P03LogP3 := by
  have hBridge1 : q11EdgeS004G038082P03LogP3 = N3.frac (394446963169112478876511815281794766406756035494870172109995530081) (142210121599131349979250542061885382156483551986392828634787728421272442721) := rfl
  have hBridge2 : q11EdgeS004G038082P03LogP2 = N3.frac (53784740534114680478891084150906302326765121) (27245012104030249772704366332851316797836988642881) := rfl
  have hBridge3 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt4 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge8 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge10 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge9.trans hBridge8
  have hInt11 : (27245012104030249772704366332851316797836988642881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (142210121599131349979250542061885382156483551986392828634787728421272442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53784740534114680478891084150906302326765121 : Int) * (7333808051354676713761 : Int) * (142210121599131349979250542061885382156483551986392828634787728421272442721 : Int) = (394446963169112478876511815281794766406756035494870172109995530081 : Int) * 27245012104030249772704366332851316797836988642881 * 5219675478804237861476641 := rfl
  have hBridge15 : (q11EdgeS004G038082P03LogP2 * (q11EdgeS004G038082P03LogY ^ 2)) = N3.frac (394446963169112478876511815281794766406756035494870172109995530081) (142210121599131349979250542061885382156483551986392828634787728421272442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142210121599131349979250542061885382156483551986392828634787728421272442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (142210121599131349979250542061885382156483551986392828634787728421272442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (394446963169112478876511815281794766406756035494870172109995530081 : Int) * 142210121599131349979250542061885382156483551986392828634787728421272442721 = (394446963169112478876511815281794766406756035494870172109995530081 : Int) * 142210121599131349979250542061885382156483551986392828634787728421272442721 := rfl
  have hBridge19 : (q11EdgeS004G038082P03LogP2 * (q11EdgeS004G038082P03LogY ^ 2)) = q11EdgeS004G038082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P03LogY ^ 2) 2 q11EdgeS004G038082P03LogP2 q11EdgeS004G038082P03LogP3 q11EdgeS004G038082P03LogP2_exact hBridge19
theorem q11EdgeS004G038082P03LogP4_exact : (q11EdgeS004G038082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P03LogP4 := by
  have hBridge1 : q11EdgeS004G038082P03LogP4 = N3.frac (2892798314322038724758956801817149031578367381824317506317814100099364172160528302144641) (742290684548754817662948334153117103805257142005329846867725070085166919955850209532625778151980161) := rfl
  have hBridge2 : q11EdgeS004G038082P03LogP3 = N3.frac (394446963169112478876511815281794766406756035494870172109995530081) (142210121599131349979250542061885382156483551986392828634787728421272442721) := rfl
  have hBridge3 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt4 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge8 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge10 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge9.trans hBridge8
  have hInt11 : (142210121599131349979250542061885382156483551986392828634787728421272442721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (742290684548754817662948334153117103805257142005329846867725070085166919955850209532625778151980161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394446963169112478876511815281794766406756035494870172109995530081 : Int) * (7333808051354676713761 : Int) * (742290684548754817662948334153117103805257142005329846867725070085166919955850209532625778151980161 : Int) = (2892798314322038724758956801817149031578367381824317506317814100099364172160528302144641 : Int) * 142210121599131349979250542061885382156483551986392828634787728421272442721 * 5219675478804237861476641 := rfl
  have hBridge15 : (q11EdgeS004G038082P03LogP3 * (q11EdgeS004G038082P03LogY ^ 2)) = N3.frac (2892798314322038724758956801817149031578367381824317506317814100099364172160528302144641) (742290684548754817662948334153117103805257142005329846867725070085166919955850209532625778151980161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (742290684548754817662948334153117103805257142005329846867725070085166919955850209532625778151980161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (742290684548754817662948334153117103805257142005329846867725070085166919955850209532625778151980161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2892798314322038724758956801817149031578367381824317506317814100099364172160528302144641 : Int) * 742290684548754817662948334153117103805257142005329846867725070085166919955850209532625778151980161 = (2892798314322038724758956801817149031578367381824317506317814100099364172160528302144641 : Int) * 742290684548754817662948334153117103805257142005329846867725070085166919955850209532625778151980161 := rfl
  have hBridge19 : (q11EdgeS004G038082P03LogP3 * (q11EdgeS004G038082P03LogY ^ 2)) = q11EdgeS004G038082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P03LogY ^ 2) 3 q11EdgeS004G038082P03LogP3 q11EdgeS004G038082P03LogP4 q11EdgeS004G038082P03LogP3_exact hBridge19
theorem q11EdgeS004G038082P03LogP5_exact : (q11EdgeS004G038082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P03LogP5 := by
  have hBridge1 : q11EdgeS004G038082P03LogP5 = N3.frac (21215227568520204406068111463083108982975348913993169753336830866207501526447984514829207153866985158377104801) (3874516484283947289925175187904672876253182694595514800913140954036296327472589258002323848016156168770441299121213596919201) := rfl
  have hBridge2 : q11EdgeS004G038082P03LogP4 = N3.frac (2892798314322038724758956801817149031578367381824317506317814100099364172160528302144641) (742290684548754817662948334153117103805257142005329846867725070085166919955850209532625778151980161) := rfl
  have hBridge3 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt4 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge8 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge10 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge9.trans hBridge8
  have hInt11 : (742290684548754817662948334153117103805257142005329846867725070085166919955850209532625778151980161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3874516484283947289925175187904672876253182694595514800913140954036296327472589258002323848016156168770441299121213596919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2892798314322038724758956801817149031578367381824317506317814100099364172160528302144641 : Int) * (7333808051354676713761 : Int) * (3874516484283947289925175187904672876253182694595514800913140954036296327472589258002323848016156168770441299121213596919201 : Int) = (21215227568520204406068111463083108982975348913993169753336830866207501526447984514829207153866985158377104801 : Int) * 742290684548754817662948334153117103805257142005329846867725070085166919955850209532625778151980161 * 5219675478804237861476641 := rfl
  have hBridge15 : (q11EdgeS004G038082P03LogP4 * (q11EdgeS004G038082P03LogY ^ 2)) = N3.frac (21215227568520204406068111463083108982975348913993169753336830866207501526447984514829207153866985158377104801) (3874516484283947289925175187904672876253182694595514800913140954036296327472589258002323848016156168770441299121213596919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3874516484283947289925175187904672876253182694595514800913140954036296327472589258002323848016156168770441299121213596919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3874516484283947289925175187904672876253182694595514800913140954036296327472589258002323848016156168770441299121213596919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21215227568520204406068111463083108982975348913993169753336830866207501526447984514829207153866985158377104801 : Int) * 3874516484283947289925175187904672876253182694595514800913140954036296327472589258002323848016156168770441299121213596919201 = (21215227568520204406068111463083108982975348913993169753336830866207501526447984514829207153866985158377104801 : Int) * 3874516484283947289925175187904672876253182694595514800913140954036296327472589258002323848016156168770441299121213596919201 := rfl
  have hBridge19 : (q11EdgeS004G038082P03LogP4 * (q11EdgeS004G038082P03LogY ^ 2)) = q11EdgeS004G038082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P03LogY ^ 2) 4 q11EdgeS004G038082P03LogP4 q11EdgeS004G038082P03LogP5 q11EdgeS004G038082P03LogP4_exact hBridge19
theorem q11EdgeS004G038082P03LogP6_exact : (q11EdgeS004G038082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P03LogP6 := by
  have hBridge1 : q11EdgeS004G038082P03LogP6 = N3.frac (155588406753335176425082505654800524522316806563285930544918791997531208667011765974104730689797930703118175462930304501800175866561) (20223718685239724909843508679831817877178418843074820264266280182155707160337822559402470095314757783030790032117624964309547721217926772118225883841) := rfl
  have hBridge2 : q11EdgeS004G038082P03LogP5 = N3.frac (21215227568520204406068111463083108982975348913993169753336830866207501526447984514829207153866985158377104801) (3874516484283947289925175187904672876253182694595514800913140954036296327472589258002323848016156168770441299121213596919201) := rfl
  have hBridge3 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hInt4 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge8 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge10 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge9.trans hBridge8
  have hInt11 : (3874516484283947289925175187904672876253182694595514800913140954036296327472589258002323848016156168770441299121213596919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20223718685239724909843508679831817877178418843074820264266280182155707160337822559402470095314757783030790032117624964309547721217926772118225883841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21215227568520204406068111463083108982975348913993169753336830866207501526447984514829207153866985158377104801 : Int) * (7333808051354676713761 : Int) * (20223718685239724909843508679831817877178418843074820264266280182155707160337822559402470095314757783030790032117624964309547721217926772118225883841 : Int) = (155588406753335176425082505654800524522316806563285930544918791997531208667011765974104730689797930703118175462930304501800175866561 : Int) * 3874516484283947289925175187904672876253182694595514800913140954036296327472589258002323848016156168770441299121213596919201 * 5219675478804237861476641 := rfl
  have hBridge15 : (q11EdgeS004G038082P03LogP5 * (q11EdgeS004G038082P03LogY ^ 2)) = N3.frac (155588406753335176425082505654800524522316806563285930544918791997531208667011765974104730689797930703118175462930304501800175866561) (20223718685239724909843508679831817877178418843074820264266280182155707160337822559402470095314757783030790032117624964309547721217926772118225883841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20223718685239724909843508679831817877178418843074820264266280182155707160337822559402470095314757783030790032117624964309547721217926772118225883841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20223718685239724909843508679831817877178418843074820264266280182155707160337822559402470095314757783030790032117624964309547721217926772118225883841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (155588406753335176425082505654800524522316806563285930544918791997531208667011765974104730689797930703118175462930304501800175866561 : Int) * 20223718685239724909843508679831817877178418843074820264266280182155707160337822559402470095314757783030790032117624964309547721217926772118225883841 = (155588406753335176425082505654800524522316806563285930544918791997531208667011765974104730689797930703118175462930304501800175866561 : Int) * 20223718685239724909843508679831817877178418843074820264266280182155707160337822559402470095314757783030790032117624964309547721217926772118225883841 := rfl
  have hBridge19 : (q11EdgeS004G038082P03LogP5 * (q11EdgeS004G038082P03LogY ^ 2)) = q11EdgeS004G038082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P03LogY ^ 2) 5 q11EdgeS004G038082P03LogP5 q11EdgeS004G038082P03LogP6 q11EdgeS004G038082P03LogP5_exact hBridge19
def q11EdgeS004G038082P03LogPositive : QI := ⟨((844589657039 : Rat) / 1099511627776), ((844589657041 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082P03LogPositive_exact : logPos q11EdgeS004G038082P03LogArgument q11EdgeS004G038082P03LogK = q11EdgeS004G038082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082P03LogArgument q11EdgeS004G038082P03LogK q11EdgeS004G038082P03LogDown q11EdgeS004G038082P03LogUp q11EdgeS004G038082P03LogY q11EdgeS004G038082P03LogH0 q11EdgeS004G038082P03LogP6 q11EdgeS004G038082P03LogPositive
    q11EdgeS004G038082P03LogDown_exact q11EdgeS004G038082P03LogUp_exact q11EdgeS004G038082P03LogY_exact q11EdgeS004G038082P03LogH0_exact q11EdgeS004G038082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P03LogDown = N3.frac (1185149283345) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082P03LogUp = N3.frac (592574641673) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G038082P03LogY = N3.frac (85637655569) (2284660911121) := rfl
  have hBridge7 : q11EdgeS004G038082P03LogH0 = N3.frac (13431492533037924116115277376732700166232206708699822957207462553209633543070577466392030838521020871729150203651140924594952428) (13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465) := rfl
  have hBridge8 : q11EdgeS004G038082P03LogP6 = N3.frac (155588406753335176425082505654800524522316806563285930544918791997531208667011765974104730689797930703118175462930304501800175866561) (20223718685239724909843508679831817877178418843074820264266280182155707160337822559402470095314757783030790032117624964309547721217926772118225883841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1185149283345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185149283344 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2284660911121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2284660911120 rfl
  have hInt15 : (0 : Int) * 2284660911121 ≤ (85637655569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85637655569 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G038082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85637655569 : Int) * (13431492533037924116115277376732700166232206708699822957207462553209633543070577466392030838521020871729150203651140924594952428 : Int) * (30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265 : Int) = (1150241531321897098670638886287532831415142762594446554220611704208231932814187239724813410075689442779401094597342612734342736865004271532 : Int) * 2284660911121 * 13425199618043877359590732026089691516217278036773458785164033405735766774692521778978052133375981124789579101455005113325031465 := rfl
  have hBridge21 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogH0) = N3.frac (1150241531321897098670638886287532831415142762594446554220611704208231932814187239724813410075689442779401094597342612734342736865004271532) (30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1150241531321897098670638886287532831415142762594446554220611704208231932814187239724813410075689442779401094597342612734342736865004271532 : Int) * (30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265 : Int) = (2300483062643794197341277772575065662830285525188893108441223408416463865628374479449626820151378885558802189194685225468685473730008543064 : Int) * 1 * 30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogH0)) = N3.frac (2300483062643794197341277772575065662830285525188893108441223408416463865628374479449626820151378885558802189194685225468685473730008543064) (30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20223718685239724909843508679831817877178418843074820264266280182155707160337822559402470095314757783030790032117624964309547721217926772118225883841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (46204339557674582126826470121992032908320182466697473586131913679521323766827473322721675473299770229856550787574297904002026403437177882986284486906264571095761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85637655569 : Int) * (155588406753335176425082505654800524522316806563285930544918791997531208667011765974104730689797930703118175462930304501800175866561 : Int) * (46204339557674582126826470121992032908320182466697473586131913679521323766827473322721675473299770229856550787574297904002026403437177882986284486906264571095761 : Int) = (13324226388071591380703064351673302130442704934366679120869411992160131146153821226960814699946418971762564304598132544377453601324177022528209 : Int) * 2284660911121 * 20223718685239724909843508679831817877178418843074820264266280182155707160337822559402470095314757783030790032117624964309547721217926772118225883841 := rfl
  have hBridge31 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogP6) = N3.frac (13324226388071591380703064351673302130442704934366679120869411992160131146153821226960814699946418971762564304598132544377453601324177022528209) (46204339557674582126826470121992032908320182466697473586131913679521323766827473322721675473299770229856550787574297904002026403437177882986284486906264571095761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2284660911121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (85637655569 : Int) * (85637655569 : Int) * (5219675478804237861476641 : Int) = (7333808051354676713761 : Int) * 2284660911121 * 2284660911121 := rfl
  have hBridge36 : (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) = N3.frac (7333808051354676713761) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G038082P03LogY ^ 2) = (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogY) := pow_two q11EdgeS004G038082P03LogY
  have hBridge38 : (q11EdgeS004G038082P03LogY ^ 2) = N3.frac (7333808051354676713761) (5219675478804237861476641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5219675478804237861476641 - (7333808051354676713761 : Int) * 1) * (5219675478804237861476641 : Int) = (5212341670752883184762880 : Int) * 1 * 5219675478804237861476641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G038082P03LogY ^ 2)) = N3.frac (5212341670752883184762880) (5219675478804237861476641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (46204339557674582126826470121992032908320182466697473586131913679521323766827473322721675473299770229856550787574297904002026403437177882986284486906264571095761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5219675478804237861476641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (46139421008843031707271221851056141330775826885496404273558352331803981898904590051736467086211880366853653829256926266244303565839462343117408388545656630804480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5212341670752883184762880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13324226388071591380703064351673302130442704934366679120869411992160131146153821226960814699946418971762564304598132544377453601324177022528209 : Int) * 5219675478804237861476641 * (46139421008843031707271221851056141330775826885496404273558352331803981898904590051736467086211880366853653829256926266244303565839462343117408388545656630804480 : Int) = (13324226388071591380703064351673302130442704934366679120869411992160131146153821226960814699946418971762564304598132544377453601324177022528209 : Int) * 46204339557674582126826470121992032908320182466697473586131913679521323766827473322721675473299770229856550787574297904002026403437177882986284486906264571095761 * (5212341670752883184762880 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogP6) / ((1 : Rat) - (q11EdgeS004G038082P03LogY ^ 2))) = N3.frac (13324226388071591380703064351673302130442704934366679120869411992160131146153821226960814699946418971762564304598132544377453601324177022528209) (46139421008843031707271221851056141330775826885496404273558352331803981898904590051736467086211880366853653829256926266244303565839462343117408388545656630804480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (46139421008843031707271221851056141330775826885496404273558352331803981898904590051736467086211880366853653829256926266244303565839462343117408388545656630804480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23069710504421515853635610925528070665387913442748202136779176165901990949452295025868233543105940183426826914628463133122151782919731171558704194272828315402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13324226388071591380703064351673302130442704934366679120869411992160131146153821226960814699946418971762564304598132544377453601324177022528209 : Int) * (23069710504421515853635610925528070665387913442748202136779176165901990949452295025868233543105940183426826914628463133122151782919731171558704194272828315402240 : Int) = (13324226388071591380703064351673302130442704934366679120869411992160131146153821226960814699946418971762564304598132544377453601324177022528209 : Int) * 1 * 46139421008843031707271221851056141330775826885496404273558352331803981898904590051736467086211880366853653829256926266244303565839462343117408388545656630804480 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogP6) / ((1 : Rat) - (q11EdgeS004G038082P03LogY ^ 2)))) = N3.frac (13324226388071591380703064351673302130442704934366679120869411992160131146153821226960814699946418971762564304598132544377453601324177022528209) (23069710504421515853635610925528070665387913442748202136779176165901990949452295025868233543105940183426826914628463133122151782919731171558704194272828315402240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G038082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G038082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G038082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G038082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((592574641673 : Int) * 1099511627776 - (1185149283345 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G038082P03LogUp - q11EdgeS004G038082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1185149283345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1185149283345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1185149283345 : Int) = (1 : Int) * 1099511627776 * (1185149283345 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G038082P03LogUp - q11EdgeS004G038082P03LogDown) / q11EdgeS004G038082P03LogDown) = N3.frac (1) (1185149283345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23069710504421515853635610925528070665387913442748202136779176165901990949452295025868233543105940183426826914628463133122151782919731171558704194272828315402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (355273541768091344145988408253132288246973867018322312906399312954890660621565343398370796563831478824773134485278332250081137456963860042004044591801556057194496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2300483062643794197341277772575065662830285525188893108441223408416463865628374479449626820151378885558802189194685225468685473730008543064 : Int) * 23069710504421515853635610925528070665387913442748202136779176165901990949452295025868233543105940183426826914628463133122151782919731171558704194272828315402240 - (13324226388071591380703064351673302130442704934366679120869411992160131146153821226960814699946418971762564304598132544377453601324177022528209 : Int) * 30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265) * (355273541768091344145988408253132288246973867018322312906399312954890660621565343398370796563831478824773134485278332250081137456963860042004044591801556057194496 : Int) = (26646452733954363964590178283703095445325974947170489593398592419294367431979093677595845312047997113706126269566588010158595481117819116654824849226283526640391 : Int) * 30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265 * 23069710504421515853635610925528070665387913442748202136779176165901990949452295025868233543105940183426826914628463133122151782919731171558704194272828315402240 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogP6) / ((1 : Rat) - (q11EdgeS004G038082P03LogY ^ 2))))) = N3.frac (26646452733954363964590178283703095445325974947170489593398592419294367431979093677595845312047997113706126269566588010158595481117819116654824849226283526640391) (355273541768091344145988408253132288246973867018322312906399312954890660621565343398370796563831478824773134485278332250081137456963860042004044591801556057194496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G038082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (355273541768091344145988408253132288246973867018322312906399312954890660621565343398370796563831478824773134485278332250081137456963860042004044591801556057194496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (169407626041455909798616603972021240352141316899453312352370888211675005255491897296128652841487636005770270578993955731430596092683725377084753318691995648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((26646452733954363964590178283703095445325974947170489593398592419294367431979093677595845312047997113706126269566588010158595481117819116654824849226283526640391 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 355273541768091344145988408253132288246973867018322312906399312954890660621565343398370796563831478824773134485278332250081137456963860042004044591801556057194496) * (169407626041455909798616603972021240352141316899453312352370888211675005255491897296128652841487636005770270578993955731430596092683725377084753318691995648000000000000000000000 : Int) = (130130437153841422278785196653554619831685318949938117788808049610387397719400704462554036758759532276133878888788362426087150318022776796045087356202326103696089926638184839091 : Int) * 355273541768091344145988408253132288246973867018322312906399312954890660621565343398370796563831478824773134485278332250081137456963860042004044591801556057194496 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogP6) / ((1 : Rat) - (q11EdgeS004G038082P03LogY ^ 2))))) + ((q11EdgeS004G038082P03LogK : Rat) * L2.lo)) = N3.frac (130130437153841422278785196653554619831685318949938117788808049610387397719400704462554036758759532276133878888788362426087150318022776796045087356202326103696089926638184839091) (169407626041455909798616603972021240352141316899453312352370888211675005255491897296128652841487636005770270578993955731430596092683725377084753318691995648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23069710504421515853635610925528070665387913442748202136779176165901990949452295025868233543105940183426826914628463133122151782919731171558704194272828315402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (197374189871161857858882449029517937914985481676845729392444062752717033678647412999094886979906377124873963602932406805600631920535477801113358106556420031774720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2300483062643794197341277772575065662830285525188893108441223408416463865628374479449626820151378885558802189194685225468685473730008543064 : Int) * 23069710504421515853635610925528070665387913442748202136779176165901990949452295025868233543105940183426826914628463133122151782919731171558704194272828315402240 + (13324226388071591380703064351673302130442704934366679120869411992160131146153821226960814699946418971762564304598132544377453601324177022528209 : Int) * 30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265) * (197374189871161857858882449029517937914985481676845729392444062752717033678647412999094886979906377124873963602932406805600631920535477801113358106556420031774720 : Int) = (14803584852196869097209083909060061094989087210393441783907724665437824641531657242293269229769828280055121682175717966914208923744611935266886538894964344727349 : Int) * 30672028791341426040118145578393428962306790386897432491183402358187557586846576332185132371300606850219058189336292478994880244642893422265 * 23069710504421515853635610925528070665387913442748202136779176165901990949452295025868233543105940183426826914628463133122151782919731171558704194272828315402240 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogP6) / ((1 : Rat) - (q11EdgeS004G038082P03LogY ^ 2))))) = N3.frac (14803584852196869097209083909060061094989087210393441783907724665437824641531657242293269229769828280055121682175717966914208923744611935266886538894964344727349) (197374189871161857858882449029517937914985481676845729392444062752717033678647412999094886979906377124873963602932406805600631920535477801113358106556420031774720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (197374189871161857858882449029517937914985481676845729392444062752717033678647412999094886979906377124873963602932406805600631920535477801113358106556420031774720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1185149283345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (355273541768091344145988408253132288246973867018322312906399312954890660621565343398370796563831478824773134485278332250081137456963860042004044591801556057194496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14803584852196869097209083909060061094989087210393441783907724665437824641531657242293269229769828280055121682175717966914208923744611935266886538894964344727349 : Int) * 1185149283345 + (1 : Int) * 197374189871161857858882449029517937914985481676845729392444062752717033678647412999094886979906377124873963602932406805600631920535477801113358106556420031774720) * (355273541768091344145988408253132288246973867018322312906399312954890660621565343398370796563831478824773134485278332250081137456963860042004044591801556057194496 : Int) = (26646452734254135506563552362529900336529280499537423314555643285083516652493914222291648325850344331588594681819412099484996597394990257401795706460225362472185 : Int) * 197374189871161857858882449029517937914985481676845729392444062752717033678647412999094886979906377124873963602932406805600631920535477801113358106556420031774720 * 1185149283345 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogP6) / ((1 : Rat) - (q11EdgeS004G038082P03LogY ^ 2))))) + ((q11EdgeS004G038082P03LogUp - q11EdgeS004G038082P03LogDown) / q11EdgeS004G038082P03LogDown)) = N3.frac (26646452734254135506563552362529900336529280499537423314555643285083516652493914222291648325850344331588594681819412099484996597394990257401795706460225362472185) (355273541768091344145988408253132288246973867018322312906399312954890660621565343398370796563831478824773134485278332250081137456963860042004044591801556057194496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G038082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (355273541768091344145988408253132288246973867018322312906399312954890660621565343398370796563831478824773134485278332250081137456963860042004044591801556057194496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (169407626041455909798616603972021240352141316899453312352370888211675005255491897296128652841487636005770270578993955731430596092683725377084753318691995648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((26646452734254135506563552362529900336529280499537423314555643285083516652493914222291648325850344331588594681819412099484996597394990257401795706460225362472185 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 355273541768091344145988408253132288246973867018322312906399312954890660621565343398370796563831478824773134485278332250081137456963860042004044591801556057194496) * (169407626041455909798616603972021240352141316899453312352370888211675005255491897296128652841487636005770270578993955731430596092683725377084753318691995648000000000000000000000 : Int) = (130130437153984364489139356781478058969787513717232079318255616945901214330414698611595543370785705181712892335985635474560114724399829805553721920931494850584154332361661990989 : Int) * 355273541768091344145988408253132288246973867018322312906399312954890660621565343398370796563831478824773134485278332250081137456963860042004044591801556057194496 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogP6) / ((1 : Rat) - (q11EdgeS004G038082P03LogY ^ 2))))) + ((q11EdgeS004G038082P03LogUp - q11EdgeS004G038082P03LogDown) / q11EdgeS004G038082P03LogDown)) + ((q11EdgeS004G038082P03LogK : Rat) * L2.hi)) = N3.frac (130130437153984364489139356781478058969787513717232079318255616945901214330414698611595543370785705181712892335985635474560114724399829805553721920931494850584154332361661990989) (169407626041455909798616603972021240352141316899453312352370888211675005255491897296128652841487636005770270578993955731430596092683725377084753318691995648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (169407626041455909798616603972021240352141316899453312352370888211675005255491897296128652841487636005770270578993955731430596092683725377084753318691995648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (844589657039 : Int) * 169407626041455909798616603972021240352141316899453312352370888211675005255491897296128652841487636005770270578993955731430596092683725377084753318691995648000000000000000000000 ≤ (130130437153841422278785196653554619831685318949938117788808049610387397719400704462554036758759532276133878888788362426087150318022776796045087356202326103696089926638184839091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78238688068785739021803447022753750677111018160489628702409539950554550243185869170297034815990839777797418609603585855338311534183203036146231453663038972427035826910046191616 rfl
  have hInt114 : (130130437153841422278785196653554619831685318949938117788808049610387397719400704462554036758759532276133878888788362426087150318022776796045087356202326103696089926638184839091 : Int) * 1099511627776 < ((844589657039 : Int)+1) * 169407626041455909798616603972021240352141316899453312352370888211675005255491897296128652841487636005770270578993955731430596092683725377084753318691995648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91168937972670170776813156949267489675030298738963683649961348261120455012306028125831618025496796227972851969390369876092284558500522340938521865028956675572964173089953808383 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogP6) / ((1 : Rat) - (q11EdgeS004G038082P03LogY ^ 2))))) + ((q11EdgeS004G038082P03LogK : Rat) * L2.lo))) = N3.frac (844589657039) 1099511627776 := root129_rdn_cert (844589657039 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (169407626041455909798616603972021240352141316899453312352370888211675005255491897296128652841487636005770270578993955731430596092683725377084753318691995648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((844589657041 : Int)-1) * 169407626041455909798616603972021240352141316899453312352370888211675005255491897296128652841487636005770270578993955731430596092683725377084753318691995648000000000000000000000 < (130130437153984364489139356781478058969787513717232079318255616945901214330414698611595543370785705181712892335985635474560114724399829805553721920931494850584154332361661990989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65997684411731832929643800489543142350542869199453635464202287053224061715660857050532650903311830884093862545452475707650824740177873851567043613252872527373490049024434110463 rfl
  have hInt118 : (130130437153984364489139356781478058969787513717232079318255616945901214330414698611595543370785705181712892335985635474560114724399829805553721920931494850584154332361661990989 : Int) * 1099511627776 ≤ (844589657041 : Int) * 169407626041455909798616603972021240352141316899453312352370888211675005255491897296128652841487636005770270578993955731430596092683725377084753318691995648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103409941629724076868972803482478098001598447699999676888168601158450943539831040245596001938175805121676408033541480023779771352505851525517709705439123120626509950975565889536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogP6) / ((1 : Rat) - (q11EdgeS004G038082P03LogY ^ 2))))) + ((q11EdgeS004G038082P03LogUp - q11EdgeS004G038082P03LogDown) / q11EdgeS004G038082P03LogDown)) + ((q11EdgeS004G038082P03LogK : Rat) * L2.hi))) = N3.frac (844589657041) 1099511627776 := root129_rup_cert (844589657041 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G038082P03LogPositive.lo = N3.frac (844589657039) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G038082P03LogPositive.hi = N3.frac (844589657041) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (844589657039 : Int) * 1099511627776 = (844589657039 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogP6) / ((1 : Rat) - (q11EdgeS004G038082P03LogY ^ 2))))) + ((q11EdgeS004G038082P03LogK : Rat) * L2.lo))) = q11EdgeS004G038082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (844589657041 : Int) * 1099511627776 = (844589657041 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G038082P03LogY * q11EdgeS004G038082P03LogP6) / ((1 : Rat) - (q11EdgeS004G038082P03LogY ^ 2))))) + ((q11EdgeS004G038082P03LogUp - q11EdgeS004G038082P03LogDown) / q11EdgeS004G038082P03LogDown)) + ((q11EdgeS004G038082P03LogK : Rat) * L2.hi))) = q11EdgeS004G038082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G038082P03LogValue : QI := ⟨((844589657039 : Rat) / 1099511627776), ((844589657041 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082P03LogValue_exact : logI q11EdgeS004G038082P03LogArgument = q11EdgeS004G038082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082P03LogArgument q11EdgeS004G038082P03LogK q11EdgeS004G038082P03LogPositive q11EdgeS004G038082P03LogValue q11EdgeS004G038082P03LogK_exact q11EdgeS004G038082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P03LogArgument = N3.frac (10745169335254687819040166044782836097921) (4984367282904469583027103969145876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4984367282904469583027103969145876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4984367282904469583027103969145876562499 rfl
  have hInt7 : (0 : Int) * 4984367282904469583027103969145876562500 < (10745169335254687819040166044782836097921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10745169335254687819040166044782836097920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P03LogPositive.lo = N3.frac (844589657039) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G038082P03LogPositive.hi = N3.frac (844589657041) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G038082P03LogValue.lo = N3.frac (844589657039) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G038082P03LogValue.hi = N3.frac (844589657041) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844589657039 : Int) * 1099511627776 = (844589657039 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G038082P03LogPositive.lo = q11EdgeS004G038082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844589657041 : Int) * 1099511627776 = (844589657041 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G038082P03LogPositive.hi = q11EdgeS004G038082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082P03AtanMagnitude : Rat := ((73100840016250123839 : Rat) / 73494465942500000000)
def q11EdgeS004G038082P03AtanReduced : Rat := ((73100840016250123839 : Rat) / 73494465942500000000)
def q11EdgeS004G038082P03AtanRatio : Rat := ((71919962237500495356 : Rat) / 513280383818750371517)
def q11EdgeS004G038082P03AtanDown : Rat := ((154061673195 : Rat) / 1099511627776)
def q11EdgeS004G038082P03AtanUp : Rat := ((38515418299 : Rat) / 274877906944)
def q11EdgeS004G038082P03AtanIndex : Nat := 3
theorem q11EdgeS004G038082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082P03AtanArgument = q11EdgeS004G038082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082P03AtanArgument = N3.frac (73100840016250123839) (73494465942500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73494465942500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73494465942499999999 rfl
  have hInt5 : (0 : Int) * 73494465942500000000 ≤ (73100840016250123839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73100840016250123839 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P03AtanMagnitude = N3.frac (73100840016250123839) (73494465942500000000) := rfl
  have hInt8 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (73100840016250123839 : Int) * 73494465942500000000 = (73100840016250123839 : Int) * 73494465942500000000 := rfl
  have hBridge11 : q11EdgeS004G038082P03AtanArgument = q11EdgeS004G038082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082P03AtanMagnitude = q11EdgeS004G038082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G038082P03AtanMagnitude = N3.frac (73100840016250123839) (73494465942500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (73494465942500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73494465942499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (73100840016250123839 : Int) * 1 ≤ (1 : Int) * 73494465942500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393625926249876161 rfl
  have hBridge6 : q11EdgeS004G038082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P03AtanReduced = N3.frac (73100840016250123839) (73494465942500000000) := rfl
  have hInt8 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (73100840016250123839 : Int) * 73494465942500000000 = (73100840016250123839 : Int) * 73494465942500000000 := rfl
  have hBridge11 : q11EdgeS004G038082P03AtanMagnitude = q11EdgeS004G038082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P03AtanIndex_exact : atIdx q11EdgeS004G038082P03AtanReduced = q11EdgeS004G038082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G038082P03AtanReduced = N3.frac (73100840016250123839) (73494465942500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (73494465942500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73494465942499999999 rfl
  have hInt12 : (1 : Int) * 73494465942500000000 ≤ (73100840016250123839 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511312254187500990712 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (73494465942500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73494465942499999999 rfl
  have hInt24 : (3 : Int) * 73494465942500000000 ≤ (73100840016250123839 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364323322302500990712 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (73494465942500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73494465942499999999 rfl
  have hInt36 : (5 : Int) * 73494465942500000000 ≤ (73100840016250123839 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217334390417500990712 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G038082P03AtanIndex]
theorem q11EdgeS004G038082P03AtanRatio_exact : (q11EdgeS004G038082P03AtanReduced - (q11EdgeS004G038082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082P03AtanReduced * ((q11EdgeS004G038082P03AtanIndex : Rat) / 4)) = q11EdgeS004G038082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G038082P03AtanReduced = N3.frac (73100840016250123839) (73494465942500000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G038082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G038082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G038082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73100840016250123839 : Int) * 4 - (3 : Int) * 73494465942500000000) * (73494465942500000000 : Int) = (17979990559375123839 : Int) * 73494465942500000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082P03AtanReduced - ((q11EdgeS004G038082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (17979990559375123839) (73494465942500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73100840016250123839 : Int) * (3 : Int) * (293977863770000000000 : Int) = (219302520048750371517 : Int) * 73494465942500000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082P03AtanReduced * ((q11EdgeS004G038082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (219302520048750371517) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 293977863770000000000 + (219302520048750371517 : Int) * 1) * (293977863770000000000 : Int) = (513280383818750371517 : Int) * 1 * 293977863770000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082P03AtanReduced * ((q11EdgeS004G038082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (513280383818750371517) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (73494465942500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (513280383818750371517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (513280383818750371517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17979990559375123839 : Int) * 293977863770000000000 * (513280383818750371517 : Int) = (71919962237500495356 : Int) * 73494465942500000000 * (513280383818750371517 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P03AtanReduced - ((q11EdgeS004G038082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P03AtanReduced * ((q11EdgeS004G038082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (71919962237500495356) (513280383818750371517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082P03AtanRatio = N3.frac (71919962237500495356) (513280383818750371517) := rfl
  have hInt35 : (513280383818750371517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (513280383818750371517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (71919962237500495356 : Int) * 513280383818750371517 = (71919962237500495356 : Int) * 513280383818750371517 := rfl
  have hBridge38 : ((q11EdgeS004G038082P03AtanReduced - ((q11EdgeS004G038082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P03AtanReduced * ((q11EdgeS004G038082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082P03AtanDown_exact : rdn q11EdgeS004G038082P03AtanRatio = q11EdgeS004G038082P03AtanDown := by
  have hBridge1 : q11EdgeS004G038082P03AtanRatio = N3.frac (71919962237500495356) (513280383818750371517) := rfl
  have hInt2 : 0 < (513280383818750371517 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (154061673195 : Int) * 513280383818750371517 ≤ (71919962237500495356 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54134908544998221441 rfl
  have hInt4 : (71919962237500495356 : Int) * 1099511627776 < ((154061673195 : Int)+1) * 513280383818750371517 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459145475273752150075 rfl
  have hBridge5 : (rdn q11EdgeS004G038082P03AtanRatio) = N3.frac (154061673195) 1099511627776 := root129_rdn_cert (154061673195 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (154061673195 : Int) * 1099511627776 = (154061673195 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082P03AtanRatio) = q11EdgeS004G038082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082P03AtanUp_exact : rup q11EdgeS004G038082P03AtanRatio = q11EdgeS004G038082P03AtanUp := by
  have hBridge1 : q11EdgeS004G038082P03AtanRatio = N3.frac (71919962237500495356) (513280383818750371517) := rfl
  have hInt2 : 0 < (513280383818750371517 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((154061673196 : Int)-1) * 513280383818750371517 < (71919962237500495356 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54134908544998221440 rfl
  have hInt4 : (71919962237500495356 : Int) * 1099511627776 ≤ (154061673196 : Int) * 513280383818750371517 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459145475273752150076 rfl
  have hBridge5 : (rup q11EdgeS004G038082P03AtanRatio) = N3.frac (154061673196) 1099511627776 := root129_rup_cert (154061673196 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P03AtanUp = N3.frac (38515418299) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (154061673196 : Int) * 274877906944 = (38515418299 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082P03AtanRatio) = q11EdgeS004G038082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082P03AtanH0 : Rat := ((197547117631646757355359823396529375035067943888401424410866827042361077910256536470702326266517917886264503243239670992977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G038082P03AtanH1 : Rat := ((162560315217823372598163890493792187718860043807606449693229385470468246577968198064478248132548597 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G038082P03AtanH2 : Rat := ((134168009037436292559856319342447050259091720244180447785600362979039043877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G038082P03AtanH3 : Rat := ((15834969605936702963504109945496967191185166909911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G038082P03AtanH4 : Rat := ((13084569023432134088195711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G038082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P03AtanP1 : Rat := ((23734999147642981508025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G038082P03AtanP2 : Rat := ((563350184538613058698433722529012103139400625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G038082P03AtanP3 : Rat := ((13371116149848497287971184797786013709383568475356315525657127515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G038082P03AtanP4 : Rat := ((317363430419689387735234903197530237974775709434511010473975232003724344600961284250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G038082P03AtanP5 : Rat := ((7532620750504380286983991730416098048323571357812997093525251306800547584617204058570976872203753720757822265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G038082P03AtanP6 : Rat := ((178786747092739301780868372640374190413885402941532467035135616727011440268685966675560015258651939708171954940625551728041484619140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G038082P03AtanH6_exact : hsum (-q11EdgeS004G038082P03AtanDown ^ 2) 6 0 = q11EdgeS004G038082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge8 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (-23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082P03AtanH5_exact : hsum (-q11EdgeS004G038082P03AtanDown ^ 2) 5 1 = q11EdgeS004G038082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge8 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (-23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-23734999147642981508025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH6)) = q11EdgeS004G038082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P03AtanDown ^ 2) 5 0 q11EdgeS004G038082P03AtanH6 q11EdgeS004G038082P03AtanH5 q11EdgeS004G038082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0537ad950dd2567e : q11EdgeS004G038082P03AtanH4 = N3.frac (13084569023432134088195711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanH4_exact : hsum (-q11EdgeS004G038082P03AtanDown ^ 2) 4 2 = q11EdgeS004G038082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge8 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (-23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P03AtanH4 = N3.frac (13084569023432134088195711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0537ad950dd2567e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23734999147642981508025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-23734999147642981508025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH5) = N3.frac (-23734999147642981508025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-23734999147642981508025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13084569023432134088195711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH5)) = N3.frac (13084569023432134088195711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13084569023432134088195711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13084569023432134088195711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH5)) = q11EdgeS004G038082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P03AtanDown ^ 2) 4 1 q11EdgeS004G038082P03AtanH5 q11EdgeS004G038082P03AtanH4 q11EdgeS004G038082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e0cbf4e5d2b3cb4f : q11EdgeS004G038082P03AtanH3 = N3.frac (15834969605936702963504109945496967191185166909911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanH3_exact : hsum (-q11EdgeS004G038082P03AtanDown ^ 2) 3 3 = q11EdgeS004G038082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge8 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (-23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P03AtanH3 = N3.frac (15834969605936702963504109945496967191185166909911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e0cbf4e5d2b3cb4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P03AtanH4 = N3.frac (13084569023432134088195711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0537ad950dd2567e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23734999147642981508025 : Int) * (13084569023432134088195711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-34506914957604162390917602054592289290013008975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH4) = N3.frac (-34506914957604162390917602054592289290013008975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-34506914957604162390917602054592289290013008975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15834969605936702963504109945496967191185166909911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH4)) = N3.frac (15834969605936702963504109945496967191185166909911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15834969605936702963504109945496967191185166909911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15834969605936702963504109945496967191185166909911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH4)) = q11EdgeS004G038082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P03AtanDown ^ 2) 3 2 q11EdgeS004G038082P03AtanH4 q11EdgeS004G038082P03AtanH3 q11EdgeS004G038082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_87f34ffa91e947b2 : q11EdgeS004G038082P03AtanH2 = N3.frac (134168009037436292559856319342447050259091720244180447785600362979039043877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanH2_exact : hsum (-q11EdgeS004G038082P03AtanDown ^ 2) 2 4 = q11EdgeS004G038082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge8 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (-23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P03AtanH2 = N3.frac (134168009037436292559856319342447050259091720244180447785600362979039043877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87f34ffa91e947b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P03AtanH3 = N3.frac (15834969605936702963504109945496967191185166909911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e0cbf4e5d2b3cb4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-23734999147642981508025 : Int) * (15834969605936702963504109945496967191185166909911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-375842990099860163611517642951535091924907963048442397952662904098535775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH3) = N3.frac (-375842990099860163611517642951535091924907963048442397952662904098535775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-375842990099860163611517642951535091924907963048442397952662904098535775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134168009037436292559856319342447050259091720244180447785600362979039043877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH3)) = N3.frac (134168009037436292559856319342447050259091720244180447785600362979039043877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134168009037436292559856319342447050259091720244180447785600362979039043877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134168009037436292559856319342447050259091720244180447785600362979039043877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH3)) = q11EdgeS004G038082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P03AtanDown ^ 2) 2 3 q11EdgeS004G038082P03AtanH3 q11EdgeS004G038082P03AtanH2 q11EdgeS004G038082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_425d584cc4f97d84 : q11EdgeS004G038082P03AtanH1 = N3.frac (162560315217823372598163890493792187718860043807606449693229385470468246577968198064478248132548597) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanH1_exact : hsum (-q11EdgeS004G038082P03AtanDown ^ 2) 1 5 = q11EdgeS004G038082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge8 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (-23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P03AtanH1 = N3.frac (162560315217823372598163890493792187718860043807606449693229385470468246577968198064478248132548597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_425d584cc4f97d84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P03AtanH2 = N3.frac (134168009037436292559856319342447050259091720244180447785600362979039043877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87f34ffa91e947b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-23734999147642981508025 : Int) * (134168009037436292559856319342447050259091720244180447785600362979039043877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-636895516028901248750926960421108368516068137951937864230939443947557435713708095763277520522585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH2) = N3.frac (-636895516028901248750926960421108368516068137951937864230939443947557435713708095763277520522585) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-636895516028901248750926960421108368516068137951937864230939443947557435713708095763277520522585 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (162560315217823372598163890493792187718860043807606449693229385470468246577968198064478248132548597 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH2)) = N3.frac (162560315217823372598163890493792187718860043807606449693229385470468246577968198064478248132548597) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (162560315217823372598163890493792187718860043807606449693229385470468246577968198064478248132548597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (162560315217823372598163890493792187718860043807606449693229385470468246577968198064478248132548597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH2)) = q11EdgeS004G038082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P03AtanDown ^ 2) 1 4 q11EdgeS004G038082P03AtanH2 q11EdgeS004G038082P03AtanH1 q11EdgeS004G038082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7955130ed3aa15d9 : q11EdgeS004G038082P03AtanH0 = N3.frac (197547117631646757355359823396529375035067943888401424410866827042361077910256536470702326266517917886264503243239670992977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanH0_exact : hsum (-q11EdgeS004G038082P03AtanDown ^ 2) 0 6 = q11EdgeS004G038082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge8 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (-23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P03AtanH0 = N3.frac (197547117631646757355359823396529375035067943888401424410866827042361077910256536470702326266517917886264503243239670992977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7955130ed3aa15d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P03AtanH1 = N3.frac (162560315217823372598163890493792187718860043807606449693229385470468246577968198064478248132548597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_425d584cc4f97d84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-23734999147642981508025 : Int) * (162560315217823372598163890493792187718860043807606449693229385470468246577968198064478248132548597 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-1286122981045204048145952847702539288319402159448786077093943411268788985040235515780365936052695134300040998661885996975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH1) = N3.frac (-1286122981045204048145952847702539288319402159448786077093943411268788985040235515780365936052695134300040998661885996975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-1286122981045204048145952847702539288319402159448786077093943411268788985040235515780365936052695134300040998661885996975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (197547117631646757355359823396529375035067943888401424410866827042361077910256536470702326266517917886264503243239670992977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH1)) = N3.frac (197547117631646757355359823396529375035067943888401424410866827042361077910256536470702326266517917886264503243239670992977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (197547117631646757355359823396529375035067943888401424410866827042361077910256536470702326266517917886264503243239670992977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (197547117631646757355359823396529375035067943888401424410866827042361077910256536470702326266517917886264503243239670992977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P03AtanDown ^ 2)) * q11EdgeS004G038082P03AtanH1)) = q11EdgeS004G038082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P03AtanDown ^ 2) 0 5 q11EdgeS004G038082P03AtanH1 q11EdgeS004G038082P03AtanH0 q11EdgeS004G038082P03AtanH1_exact hBridge33
theorem q11EdgeS004G038082P03AtanP0_exact : (q11EdgeS004G038082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G038082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_29123350d19a5cd0 : q11EdgeS004G038082P03AtanP1 = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanP1_exact : (q11EdgeS004G038082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G038082P03AtanP1 = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_29123350d19a5cd0
  have hBridge2 : q11EdgeS004G038082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge10 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23734999147642981508025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P03AtanP0 * (q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23734999147642981508025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (23734999147642981508025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P03AtanP0 * (q11EdgeS004G038082P03AtanDown ^ 2)) = q11EdgeS004G038082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P03AtanDown ^ 2) 0 q11EdgeS004G038082P03AtanP0 q11EdgeS004G038082P03AtanP1 q11EdgeS004G038082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d4fc8c87f3babdef : q11EdgeS004G038082P03AtanP2 = N3.frac (563350184538613058698433722529012103139400625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanP2_exact : (q11EdgeS004G038082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G038082P03AtanP2 = N3.frac (563350184538613058698433722529012103139400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4fc8c87f3babdef
  have hBridge2 : q11EdgeS004G038082P03AtanP1 = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_29123350d19a5cd0
  have hBridge3 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge10 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23734999147642981508025 : Int) * (23734999147642981508025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (563350184538613058698433722529012103139400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P03AtanP1 * (q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (563350184538613058698433722529012103139400625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (563350184538613058698433722529012103139400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (563350184538613058698433722529012103139400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P03AtanP1 * (q11EdgeS004G038082P03AtanDown ^ 2)) = q11EdgeS004G038082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P03AtanDown ^ 2) 1 q11EdgeS004G038082P03AtanP1 q11EdgeS004G038082P03AtanP2 q11EdgeS004G038082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2979194c499269fa : q11EdgeS004G038082P03AtanP3 = N3.frac (13371116149848497287971184797786013709383568475356315525657127515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanP3_exact : (q11EdgeS004G038082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G038082P03AtanP3 = N3.frac (13371116149848497287971184797786013709383568475356315525657127515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2979194c499269fa
  have hBridge2 : q11EdgeS004G038082P03AtanP2 = N3.frac (563350184538613058698433722529012103139400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4fc8c87f3babdef
  have hBridge3 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge10 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (563350184538613058698433722529012103139400625 : Int) * (23734999147642981508025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (13371116149848497287971184797786013709383568475356315525657127515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P03AtanP2 * (q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (13371116149848497287971184797786013709383568475356315525657127515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13371116149848497287971184797786013709383568475356315525657127515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (13371116149848497287971184797786013709383568475356315525657127515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P03AtanP2 * (q11EdgeS004G038082P03AtanDown ^ 2)) = q11EdgeS004G038082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P03AtanDown ^ 2) 2 q11EdgeS004G038082P03AtanP2 q11EdgeS004G038082P03AtanP3 q11EdgeS004G038082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_20f2b8f71a4c55c3 : q11EdgeS004G038082P03AtanP4 = N3.frac (317363430419689387735234903197530237974775709434511010473975232003724344600961284250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanP4_exact : (q11EdgeS004G038082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G038082P03AtanP4 = N3.frac (317363430419689387735234903197530237974775709434511010473975232003724344600961284250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20f2b8f71a4c55c3
  have hBridge2 : q11EdgeS004G038082P03AtanP3 = N3.frac (13371116149848497287971184797786013709383568475356315525657127515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2979194c499269fa
  have hBridge3 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge10 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13371116149848497287971184797786013709383568475356315525657127515625 : Int) * (23734999147642981508025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (317363430419689387735234903197530237974775709434511010473975232003724344600961284250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P03AtanP3 * (q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (317363430419689387735234903197530237974775709434511010473975232003724344600961284250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (317363430419689387735234903197530237974775709434511010473975232003724344600961284250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (317363430419689387735234903197530237974775709434511010473975232003724344600961284250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P03AtanP3 * (q11EdgeS004G038082P03AtanDown ^ 2)) = q11EdgeS004G038082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P03AtanDown ^ 2) 3 q11EdgeS004G038082P03AtanP3 q11EdgeS004G038082P03AtanP4 q11EdgeS004G038082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a28dad49a2be6ec : q11EdgeS004G038082P03AtanP5 = N3.frac (7532620750504380286983991730416098048323571357812997093525251306800547584617204058570976872203753720757822265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanP5_exact : (q11EdgeS004G038082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G038082P03AtanP5 = N3.frac (7532620750504380286983991730416098048323571357812997093525251306800547584617204058570976872203753720757822265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a28dad49a2be6ec
  have hBridge2 : q11EdgeS004G038082P03AtanP4 = N3.frac (317363430419689387735234903197530237974775709434511010473975232003724344600961284250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20f2b8f71a4c55c3
  have hBridge3 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge10 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (317363430419689387735234903197530237974775709434511010473975232003724344600961284250390625 : Int) * (23734999147642981508025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7532620750504380286983991730416098048323571357812997093525251306800547584617204058570976872203753720757822265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P03AtanP4 * (q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (7532620750504380286983991730416098048323571357812997093525251306800547584617204058570976872203753720757822265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7532620750504380286983991730416098048323571357812997093525251306800547584617204058570976872203753720757822265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7532620750504380286983991730416098048323571357812997093525251306800547584617204058570976872203753720757822265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P03AtanP4 * (q11EdgeS004G038082P03AtanDown ^ 2)) = q11EdgeS004G038082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P03AtanDown ^ 2) 4 q11EdgeS004G038082P03AtanP4 q11EdgeS004G038082P03AtanP5 q11EdgeS004G038082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_658758c3d441fce5 : q11EdgeS004G038082P03AtanP6 = N3.frac (178786747092739301780868372640374190413885402941532467035135616727011440268685966675560015258651939708171954940625551728041484619140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanP6_exact : (q11EdgeS004G038082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G038082P03AtanP6 = N3.frac (178786747092739301780868372640374190413885402941532467035135616727011440268685966675560015258651939708171954940625551728041484619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_658758c3d441fce5
  have hBridge2 : q11EdgeS004G038082P03AtanP5 = N3.frac (7532620750504380286983991730416098048323571357812997093525251306800547584617204058570976872203753720757822265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a28dad49a2be6ec
  have hBridge3 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (154061673195 : Int) * (154061673195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23734999147642981508025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P03AtanDown ^ 2) = (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanDown) := pow_two q11EdgeS004G038082P03AtanDown
  have hBridge10 : (q11EdgeS004G038082P03AtanDown ^ 2) = N3.frac (23734999147642981508025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7532620750504380286983991730416098048323571357812997093525251306800547584617204058570976872203753720757822265625 : Int) * (23734999147642981508025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (178786747092739301780868372640374190413885402941532467035135616727011440268685966675560015258651939708171954940625551728041484619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P03AtanP5 * (q11EdgeS004G038082P03AtanDown ^ 2)) = N3.frac (178786747092739301780868372640374190413885402941532467035135616727011440268685966675560015258651939708171954940625551728041484619140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178786747092739301780868372640374190413885402941532467035135616727011440268685966675560015258651939708171954940625551728041484619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (178786747092739301780868372640374190413885402941532467035135616727011440268685966675560015258651939708171954940625551728041484619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P03AtanP5 * (q11EdgeS004G038082P03AtanDown ^ 2)) = q11EdgeS004G038082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P03AtanDown ^ 2) 5 q11EdgeS004G038082P03AtanP5 q11EdgeS004G038082P03AtanP6 q11EdgeS004G038082P03AtanP5_exact hBridge19
def q11EdgeS004G038082P03AtanSeries : QI := ⟨((478308735960896130402509324686003136152070981946483950202159145441056008444273549813465208988956779397120261743049435025333660406302963911797975250974163726945 : Rat) / (1001 * 2 ^ 520)), ((478308735968262805253314235584533795187364993817591031012643308623908797351730595178137680674765335106602515080042699417896934020216889922455628774182459411871 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G038082P03AtanShifted : QI := ⟨((1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G038082P03AtanPositive : QI := ⟨((1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G038082P03AtanValue : QI := ⟨((860602099983 : Rat) / 1099511627776), ((860602099987 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5b499c1c48d8894c : q11EdgeS004G038082P03AtanSeries.lo = N3.frac (478308735960896130402509324686003136152070981946483950202159145441056008444273549813465208988956779397120261743049435025333660406302963911797975250974163726945) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b26a8ac1aa53688 : q11EdgeS004G038082P03AtanSeries.hi = N3.frac (478308735968262805253314235584533795187364993817591031012643308623908797351730595178137680674765335106602515080042699417896934020216889922455628774182459411871) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanSeries_exact : atser q11EdgeS004G038082P03AtanRatio = q11EdgeS004G038082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082P03AtanRatio q11EdgeS004G038082P03AtanDown q11EdgeS004G038082P03AtanUp q11EdgeS004G038082P03AtanH0 q11EdgeS004G038082P03AtanP6 q11EdgeS004G038082P03AtanSeries
    q11EdgeS004G038082P03AtanDown_exact q11EdgeS004G038082P03AtanUp_exact q11EdgeS004G038082P03AtanH0_exact q11EdgeS004G038082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P03AtanDown = N3.frac (154061673195) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082P03AtanUp = N3.frac (38515418299) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G038082P03AtanH0 = N3.frac (197547117631646757355359823396529375035067943888401424410866827042361077910256536470702326266517917886264503243239670992977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7955130ed3aa15d9
  have hBridge7 : q11EdgeS004G038082P03AtanP6 = N3.frac (178786747092739301780868372640374190413885402941532467035135616727011440268685966675560015258651939708171954940625551728041484619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_658758c3d441fce5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (154061673195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154061673195 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G038082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (154061673195 : Int) * (197547117631646757355359823396529375035067943888401424410866827042361077910256536470702326266517917886264503243239670992977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (30434439477180985121362907593749023473870229235955497798559460514466820806197876060361940481398547936005527077989007785579343714151515 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanH0) = N3.frac (30434439477180985121362907593749023473870229235955497798559460514466820806197876060361940481398547936005527077989007785579343714151515) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (154061673195 : Int) * (178786747092739301780868372640374190413885402941532467035135616727011440268685966675560015258651939708171954940625551728041484619140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (27544185402198718668296624729032807786056714738159266628849173966701612039700560390052787664387648531573231392926919379192094720796662010498046875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanP6) = N3.frac (27544185402198718668296624729032807786056714738159266628849173966701612039700560390052787664387648531573231392926919379192094720796662010498046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27544185402198718668296624729032807786056714738159266628849173966701612039700560390052787664387648531573231392926919379192094720796662010498046875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (27544185402198718668296624729032807786056714738159266628849173966701612039700560390052787664387648531573231392926919379192094720796662010498046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanP6) / (13 : Rat)) = N3.frac (27544185402198718668296624729032807786056714738159266628849173966701612039700560390052787664387648531573231392926919379192094720796662010498046875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((30434439477180985121362907593749023473870229235955497798559460514466820806197876060361940481398547936005527077989007785579343714151515 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (27544185402198718668296624729032807786056714738159266628849173966701612039700560390052787664387648531573231392926919379192094720796662010498046875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (478308735960896130402509324686003136152070981946483950202159145441056008444273549813465208988956779397120261743049435025333660406302963911797975250974163726945 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanH0) - ((q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanP6) / (13 : Rat))) = N3.frac (478308735960896130402509324686003136152070981946483950202159145441056008444273549813465208988956779397120261743049435025333660406302963911797975250974163726945) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((30434439477180985121362907593749023473870229235955497798559460514466820806197876060361940481398547936005527077989007785579343714151515 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (27544185402198718668296624729032807786056714738159266628849173966701612039700560390052787664387648531573231392926919379192094720796662010498046875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (478308735965137934954447927360920816360342034345536684271835672501898781235145598067579095289024908697435959616911712659844405990698546498800661200590862945695 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanH0) + ((q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanP6) / (13 : Rat))) = N3.frac (478308735965137934954447927360920816360342034345536684271835672501898781235145598067579095289024908697435959616911712659844405990698546498800661200590862945695) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38515418299 : Int) * 1099511627776 - (154061673195 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G038082P03AtanUp - q11EdgeS004G038082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((478308735965137934954447927360920816360342034345536684271835672501898781235145598067579095289024908697435959616911712659844405990698546498800661200590862945695 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (478308735968262805253314235584533795187364993817591031012643308623908797351730595178137680674765335106602515080042699417896934020216889922455628774182459411871 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanH0) + ((q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P03AtanUp - q11EdgeS004G038082P03AtanDown)) = N3.frac (478308735968262805253314235584533795187364993817591031012643308623908797351730595178137680674765335106602515080042699417896934020216889922455628774182459411871) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G038082P03AtanSeries.lo = N3.frac (478308735960896130402509324686003136152070981946483950202159145441056008444273549813465208988956779397120261743049435025333660406302963911797975250974163726945) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b499c1c48d8894c
  have hBridge52 : q11EdgeS004G038082P03AtanSeries.hi = N3.frac (478308735968262805253314235584533795187364993817591031012643308623908797351730595178137680674765335106602515080042699417896934020216889922455628774182459411871) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b26a8ac1aa53688
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (478308735960896130402509324686003136152070981946483950202159145441056008444273549813465208988956779397120261743049435025333660406302963911797975250974163726945 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (478308735960896130402509324686003136152070981946483950202159145441056008444273549813465208988956779397120261743049435025333660406302963911797975250974163726945 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanH0) - ((q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanP6) / (13 : Rat))) = q11EdgeS004G038082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (478308735968262805253314235584533795187364993817591031012643308623908797351730595178137680674765335106602515080042699417896934020216889922455628774182459411871 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (478308735968262805253314235584533795187364993817591031012643308623908797351730595178137680674765335106602515080042699417896934020216889922455628774182459411871 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanH0) + ((q11EdgeS004G038082P03AtanDown * q11EdgeS004G038082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P03AtanUp - q11EdgeS004G038082P03AtanDown)) = q11EdgeS004G038082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_db6c187bf32d54e1 : q11EdgeS004G038082P03AtanShifted.lo = N3.frac (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5589fd16ac760a25 : q11EdgeS004G038082P03AtanShifted.hi = N3.frac (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanShifted_exact : atanS q11EdgeS004G038082P03AtanReduced = q11EdgeS004G038082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082P03AtanReduced q11EdgeS004G038082P03AtanRatio q11EdgeS004G038082P03AtanIndex q11EdgeS004G038082P03AtanSeries q11EdgeS004G038082P03AtanShifted
    q11EdgeS004G038082P03AtanIndex_exact q11EdgeS004G038082P03AtanRatio_exact q11EdgeS004G038082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082P03AtanSeries.lo = N3.frac (478308735960896130402509324686003136152070981946483950202159145441056008444273549813465208988956779397120261743049435025333660406302963911797975250974163726945) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b499c1c48d8894c
  have hBridge9 : q11EdgeS004G038082P03AtanSeries.hi = N3.frac (478308735968262805253314235584533795187364993817591031012643308623908797351730595178137680674765335106602515080042699417896934020216889922455628774182459411871) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b26a8ac1aa53688
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (478308735960896130402509324686003136152070981946483950202159145441056008444273549813465208988956779397120261743049435025333660406302963911797975250974163726945 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G038082P03AtanSeries.lo) = N3.frac (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (478308735968262805253314235584533795187364993817591031012643308623908797351730595178137680674765335106602515080042699417896934020216889922455628774182459411871 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G038082P03AtanSeries.hi) = N3.frac (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082P03AtanShifted.lo = N3.frac (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db6c187bf32d54e1
  have hBridge21 : q11EdgeS004G038082P03AtanShifted.hi = N3.frac (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5589fd16ac760a25
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G038082P03AtanSeries.lo) = q11EdgeS004G038082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G038082P03AtanSeries.hi) = q11EdgeS004G038082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_49c909984feda83a : q11EdgeS004G038082P03AtanPositive.lo = N3.frac (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d184150d85b557de : q11EdgeS004G038082P03AtanPositive.hi = N3.frac (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P03AtanPositive_exact : atanP q11EdgeS004G038082P03AtanMagnitude = q11EdgeS004G038082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082P03AtanMagnitude q11EdgeS004G038082P03AtanReduced q11EdgeS004G038082P03AtanShifted q11EdgeS004G038082P03AtanPositive
    q11EdgeS004G038082P03AtanReduced_exact q11EdgeS004G038082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P03AtanMagnitude = N3.frac (73100840016250123839) (73494465942500000000) := rfl
  have hInt5 : 0 < (73494465942500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73494465942499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (73100840016250123839 : Int) * 1 ≤ (1 : Int) * 73494465942500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393625926249876161 rfl
  have hBridge8 : q11EdgeS004G038082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P03AtanShifted.lo = N3.frac (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db6c187bf32d54e1
  have hBridge10 : q11EdgeS004G038082P03AtanShifted.hi = N3.frac (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5589fd16ac760a25
  have hBridge11 : q11EdgeS004G038082P03AtanPositive.lo = N3.frac (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49c909984feda83a
  have hBridge12 : q11EdgeS004G038082P03AtanPositive.hi = N3.frac (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d184150d85b557de
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G038082P03AtanShifted.lo = q11EdgeS004G038082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G038082P03AtanShifted.hi = q11EdgeS004G038082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G038082P03AtanValue_exact : atanI q11EdgeS004G038082P03AtanArgument = q11EdgeS004G038082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082P03AtanArgument q11EdgeS004G038082P03AtanMagnitude q11EdgeS004G038082P03AtanPositive q11EdgeS004G038082P03AtanValue
    q11EdgeS004G038082P03AtanMagnitude_exact q11EdgeS004G038082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P03AtanArgument = N3.frac (73100840016250123839) (73494465942500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73494465942500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73494465942499999999 rfl
  have hInt7 : (0 : Int) * 73494465942500000000 ≤ (73100840016250123839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73100840016250123839 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P03AtanPositive.lo = N3.frac (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49c909984feda83a
  have hBridge10 : q11EdgeS004G038082P03AtanPositive.hi = N3.frac (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d184150d85b557de
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (860602099983 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1473267161065121388102696619964042840056132655846565416649495400841420569911607460459945624429846124033447133657003790655353985287254636655950301259491182150197710005706162176 rfl
  have hInt13 : (1282343836489515168911598700762249021724178643344008775842586211216422713916787479068835396828790705118342730895741322190216801428921008324584427244136194195298308373958386901 : Int) * 1099511627776 < ((860602099983 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 165064838186897617838904823298170535628296688197988510486891928890694395188932154259131056779268906620571651748840024884759251613961002567240626798991505849802289994293837823 rfl
  have hBridge14 : (rdn q11EdgeS004G038082P03AtanPositive.lo) = N3.frac (860602099983) 1099511627776 := root129_rdn_cert (860602099983 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((860602099987 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 420530389289234578781830286150969227359300943971451308219943822251457606037169218812775379891276560332913278490514273144380481266620159090828362738004815628616121613302104063 rfl
  have hInt17 : (1282343836493027873214501276315869374086640903218852048106936871326216621685446581664162219133086761180835861788086904388040044769301372828495079918907576462846961643325463339 : Int) * 1099511627776 ≤ (860602099987 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1217801609962784427159771157111244148325128400073102618916443507480657359063370395906301301317838470321105506915329542395732755634595480132362565320477872371383878386697895936 rfl
  have hBridge18 : (rup q11EdgeS004G038082P03AtanPositive.hi) = N3.frac (860602099987) 1099511627776 := root129_rup_cert (860602099987 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082P03AtanValue.lo = N3.frac (860602099983) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G038082P03AtanValue.hi = N3.frac (860602099987) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (860602099983 : Int) * 1099511627776 = (860602099983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082P03AtanPositive.lo) = q11EdgeS004G038082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (860602099987 : Int) * 1099511627776 = (860602099987 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082P03AtanPositive.hi) = q11EdgeS004G038082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082P03 : EV := ⟨⟨((12167461745 : Rat) / 68719476736), ((97339693963 : Rat) / 549755813888)⟩, ⟨((844589657039 : Rat) / 2199023255552), ((844589657041 : Rat) / 2199023255552)⟩, ⟨((860602099983 : Rat) / 1099511627776), ((860602099987 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G038082P03AtU_exact : edge q11EdgeS004G038082P03U q11EdgeS004G038082Y = q11EdgeS004G038082P03 := by
  refine q11Edge082_exact q11EdgeS004G038082P03U q11EdgeS004G038082Y q11EdgeS004G038082P03LogArgument q11EdgeS004G038082P03AtanArgument q11EdgeS004G038082P03LogValue q11EdgeS004G038082P03AtanValue q11EdgeS004G038082P03
    q11EdgeS004G038082P03LogArgument_exact q11EdgeS004G038082P03AtanArgument_exact q11EdgeS004G038082P03LogValue_exact q11EdgeS004G038082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P03U = N3.frac (73100840016250123839) (70600051578624711250) := rfl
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
  have hInt17 : 0 < (70600051578624711250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70600051578624711249 rfl
  have hInt18 : (0 : Int) * 70600051578624711250 ≤ (73100840016250123839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73100840016250123839 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082P03LogValue.lo = N3.frac (844589657039) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G038082P03LogValue.hi = N3.frac (844589657041) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844589657039 : Int) * (2199023255552 : Int) = (844589657039 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.lo) = N3.frac (844589657039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844589657041 : Int) * (2199023255552 : Int) = (844589657041 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.hi) = N3.frac (844589657041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082P03AtanValue.lo = N3.frac (860602099983) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G038082P03AtanValue.hi = N3.frac (860602099987) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844589657039 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1354433598513 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1354433598513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (70600051578624711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73100840016250123839 : Int) * (-1354433598513 : Int) * (155251155264566429427810959360000 : Int) = (-99010233797532764627538656251407 : Int) * 70600051578624711250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.lo) - (1 : Rat))) = N3.frac (-99010233797532764627538656251407) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (860602099983 : Int) * (485159860201770091961909248 : Int) = (395309323295278583306109375 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082P03AtanValue.lo) = N3.frac (395309323295278583306109375) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-99010233797532764627538656251407 : Int) * 485159860201770091961909248 + (395309323295278583306109375 : Int) * 155251155264566429427810959360000) * (155251155264566429427810959360000 : Int) = (27488749656956382030416343748593 : Int) * 155251155264566429427810959360000 * 485159860201770091961909248 := rfl
  have hBridge57 : ((q11EdgeS004G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P03AtanValue.lo)) = N3.frac (27488749656956382030416343748593) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844589657041 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1354433598511 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1354433598511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (70600051578624711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (73100840016250123839 : Int) * (-1354433598511 : Int) * (155251155264566429427810959360000 : Int) = (-99010233797386562947506156003729 : Int) * 70600051578624711250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.hi) - (1 : Rat))) = N3.frac (-99010233797386562947506156003729) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (860602099987 : Int) * (485159860201770091961909248 : Int) = (395309323297115944954671875 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082P03AtanValue.hi) = N3.frac (395309323297115944954671875) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (155251155264566429427810959360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-99010233797386562947506156003729 : Int) * 485159860201770091961909248 + (395309323297115944954671875 : Int) * 155251155264566429427810959360000) * (155251155264566429427810959360000 : Int) = (27488749657690539437988843996271 : Int) * 155251155264566429427810959360000 * 485159860201770091961909248 := rfl
  have hBridge77 : ((q11EdgeS004G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P03AtanValue.hi)) = N3.frac (27488749657690539437988843996271) (155251155264566429427810959360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (155251155264566429427810959360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (194679387920 : Int) * 155251155264566429427810959360000 ≤ (27488749656956382030416343748593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68395062908676664337056208519168 rfl
  have hInt80 : (27488749656956382030416343748593 : Int) * 1099511627776 < ((194679387920 : Int)+1) * 155251155264566429427810959360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86856092355889765090754750840831 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P03AtanValue.lo))) = N3.frac (194679387920) 1099511627776 := root129_rdn_cert (194679387920 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (155251155264566429427810959360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((194679387926 : Int)-1) * 155251155264566429427810959360000 < (27488749657690539437988843996271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99353892829692533256602356023295 rfl
  have hInt84 : (27488749657690539437988843996271 : Int) * 1099511627776 ≤ (194679387926 : Int) * 155251155264566429427810959360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55897262434873896171208603336704 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P03AtanValue.hi))) = N3.frac (194679387926) 1099511627776 := root129_rup_cert (194679387926 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082P03.g.lo = N3.frac (12167461745) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (194679387920 : Int) * 68719476736 = (12167461745 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P03AtanValue.lo))) = q11EdgeS004G038082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082P03.g.hi = N3.frac (97339693963) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (194679387926 : Int) * 549755813888 = (97339693963 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P03AtanValue.hi))) = q11EdgeS004G038082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082P03.l.lo = N3.frac (844589657039) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844589657039 : Int) * 2199023255552 = (844589657039 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.lo) = q11EdgeS004G038082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082P03.l.hi = N3.frac (844589657041) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844589657041 : Int) * 2199023255552 = (844589657041 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P03LogValue.hi) = q11EdgeS004G038082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082P03.a.lo = N3.frac (860602099983) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (860602099983 : Int) * 1099511627776 = (860602099983 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G038082P03AtanValue.lo = q11EdgeS004G038082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082P03.a.hi = N3.frac (860602099987) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (860602099987 : Int) * 1099511627776 = (860602099987 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G038082P03AtanValue.hi = q11EdgeS004G038082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082P03_exact : edge (q11EdgeS004G038082X - pinnedEdge 3) q11EdgeS004G038082Y = q11EdgeS004G038082P03 := by
  rw [q11EdgeS004G038082P03U_exact]
  exact q11EdgeS004G038082P03AtU_exact

end Li2Lean.P0.Q11Data
end
