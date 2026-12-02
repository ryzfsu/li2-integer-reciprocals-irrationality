/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082P03U : Rat := ((2218971936934047139431 : Rat) / 1260033621086110501250)
def q11EdgeS002G036082P03LogArgument : Rat := ((4989608097322926974975786325511233955003761 : Rat) / 1587684726267375894399740070925526251562500)
def q11EdgeS002G036082P03AtanArgument : Rat := ((739657312311349046477 : Rat) / 85486607412500000000)
theorem q11EdgeS002G036082P03U_exact : q11EdgeS002G036082X - pinnedEdge 3 = q11EdgeS002G036082P03U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260033621086110501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 32 - (20 : Int) * 5040134484344442005000) * (1260033621086110501250 : Int) = (2218971936934047139431 : Int) * 5040134484344442005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G036082X - pinnedEdge 3) = N3.frac (2218971936934047139431) (1260033621086110501250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082P03U = N3.frac (2218971936934047139431) (1260033621086110501250) := rfl
  have hInt9 : (1260033621086110501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260033621086110501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2218971936934047139431 : Int) * 1260033621086110501250 = (2218971936934047139431 : Int) * 1260033621086110501250 := rfl
  have hBridge12 : (q11EdgeS002G036082X - pinnedEdge 3) = q11EdgeS002G036082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082P03LogArgument_exact : q11EdgeS002G036082P03U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082P03LogArgument := by
  have hBridge1 : q11EdgeS002G036082P03U = N3.frac (2218971936934047139431) (1260033621086110501250) := rfl
  have hInt2 : (1260033621086110501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260033621086110501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1587684726267375894399740070925526251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218971936934047139431 : Int) * (2218971936934047139431 : Int) * (1587684726267375894399740070925526251562500 : Int) = (4923836456900836875469380075511233955003761 : Int) * 1260033621086110501250 * 1260033621086110501250 := rfl
  have hBridge6 : (q11EdgeS002G036082P03U * q11EdgeS002G036082P03U) = N3.frac (4923836456900836875469380075511233955003761) (1587684726267375894399740070925526251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03U ^ 2) = (q11EdgeS002G036082P03U * q11EdgeS002G036082P03U) := pow_two q11EdgeS002G036082P03U
  have hBridge8 : (q11EdgeS002G036082P03U ^ 2) = N3.frac (4923836456900836875469380075511233955003761) (1587684726267375894399740070925526251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (1587684726267375894399740070925526251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1587684726267375894399740070925526251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4923836456900836875469380075511233955003761 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 1587684726267375894399740070925526251562500) * (1587684726267375894399740070925526251562500 : Int) = (4989608097322926974975786325511233955003761 : Int) * 1587684726267375894399740070925526251562500 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082P03U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (4989608097322926974975786325511233955003761) (1587684726267375894399740070925526251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082P03LogArgument = N3.frac (4989608097322926974975786325511233955003761) (1587684726267375894399740070925526251562500) := rfl
  have hInt23 : (1587684726267375894399740070925526251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1587684726267375894399740070925526251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4989608097322926974975786325511233955003761 : Int) * 1587684726267375894399740070925526251562500 = (4989608097322926974975786325511233955003761 : Int) * 1587684726267375894399740070925526251562500 := rfl
  have hBridge26 : ((q11EdgeS002G036082P03U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082P03AtanArgument_exact : q11EdgeS002G036082P03U / q11EdgeS002G036082Y = q11EdgeS002G036082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G036082P03U = N3.frac (2218971936934047139431) (1260033621086110501250) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (1260033621086110501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85486607412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2218971936934047139431 : Int) * 1008026896868888401 * (85486607412500000000 : Int) = (739657312311349046477 : Int) * 1260033621086110501250 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082P03U / q11EdgeS002G036082Y) = N3.frac (739657312311349046477) (85486607412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082P03AtanArgument = N3.frac (739657312311349046477) (85486607412500000000) := rfl
  have hInt10 : (85486607412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (85486607412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (739657312311349046477 : Int) * 85486607412500000000 = (739657312311349046477 : Int) * 85486607412500000000 := rfl
  have hBridge13 : (q11EdgeS002G036082P03U / q11EdgeS002G036082Y) = q11EdgeS002G036082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082P03LogK : Int := 2
def q11EdgeS002G036082P03LogDown : Rat := ((863857293309 : Rat) / 1099511627776)
def q11EdgeS002G036082P03LogUp : Rat := ((431928646655 : Rat) / 549755813888)
def q11EdgeS002G036082P03LogY : Rat := ((-235654334467 : Rat) / 1963368921085)
theorem q11EdgeS002G036082P03LogK_exact : logRed q11EdgeS002G036082P03LogArgument = q11EdgeS002G036082P03LogK := by
  have hBridge1 : q11EdgeS002G036082P03LogArgument = N3.frac (4989608097322926974975786325511233955003761) (1587684726267375894399740070925526251562500) := rfl
  have hInt2 : (1587684726267375894399740070925526251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-373794608597941506877670170871386843894659 : Int) * 4989608097322926974975786325511233955003761 + (1174722270069788845997119440383623159459189 : Int) * 1587684726267375894399740070925526251562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082P03LogArgument.num = (4989608097322926974975786325511233955003761 : Int) ∧ q11EdgeS002G036082P03LogArgument.den = (1587684726267375894399740070925526251562500 : Nat) := N3.canonical hInt2 (-373794608597941506877670170871386843894659) (1174722270069788845997119440383623159459189) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4989608097322926974975786325511233955003761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4989608097322926974975786325511233955003761 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4989608097322926974975786325511233955003761 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1587684726267375894399740070925526251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1587684726267375894399740070925526251562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1587684726267375894399740070925526251562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1587684726267375894399740070925526251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3175369452534751788799480141851052503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4989608097322926974975786325511233955003761 : Int) * 1 * (3175369452534751788799480141851052503125000 : Int) = (4989608097322926974975786325511233955003761 : Int) * 1587684726267375894399740070925526251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082P03LogArgument / pow2z (1 : Int)) = N3.frac (4989608097322926974975786325511233955003761) (3175369452534751788799480141851052503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3175369452534751788799480141851052503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3175369452534751788799480141851052503124999 rfl
  have hInt41 : (4 : Int) * 3175369452534751788799480141851052503125000 < (4989608097322926974975786325511233955003761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2267346481829773769729438409129491852511282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G036082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G036082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4989608097322926974975786325511233955003761 : Int) - (Nat.log2 1587684726267375894399740070925526251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G036082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G036082P03LogDown_exact : rdn (q11EdgeS002G036082P03LogArgument / pow2z q11EdgeS002G036082P03LogK) = q11EdgeS002G036082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G036082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P03LogArgument = N3.frac (4989608097322926974975786325511233955003761) (1587684726267375894399740070925526251562500) := rfl
  have hInt10 : (1587684726267375894399740070925526251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4989608097322926974975786325511233955003761 : Int) * 1 * (6350738905069503577598960283702105006250000 : Int) = (4989608097322926974975786325511233955003761 : Int) * 1587684726267375894399740070925526251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P03LogArgument / pow2z q11EdgeS002G036082P03LogK) = N3.frac (4989608097322926974975786325511233955003761) (6350738905069503577598960283702105006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6350738905069503577598960283702105006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (863857293309 : Int) * 6350738905069503577598960283702105006250000 ≤ (4989608097322926974975786325511233955003761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6338007115476565176927464475724069130815536 rfl
  have hInt18 : (4989608097322926974975786325511233955003761 : Int) * 1099511627776 < ((863857293309 : Int)+1) * 6350738905069503577598960283702105006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12731789592938400671495807978035875434463 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082P03LogArgument / pow2z q11EdgeS002G036082P03LogK)) = N3.frac (863857293309) 1099511627776 := root129_rdn_cert (863857293309 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P03LogDown = N3.frac (863857293309) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863857293309 : Int) * 1099511627776 = (863857293309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082P03LogArgument / pow2z q11EdgeS002G036082P03LogK)) = q11EdgeS002G036082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P03LogUp_exact : rup (q11EdgeS002G036082P03LogArgument / pow2z q11EdgeS002G036082P03LogK) = q11EdgeS002G036082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G036082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P03LogArgument = N3.frac (4989608097322926974975786325511233955003761) (1587684726267375894399740070925526251562500) := rfl
  have hInt10 : (1587684726267375894399740070925526251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4989608097322926974975786325511233955003761 : Int) * 1 * (6350738905069503577598960283702105006250000 : Int) = (4989608097322926974975786325511233955003761 : Int) * 1587684726267375894399740070925526251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P03LogArgument / pow2z q11EdgeS002G036082P03LogK) = N3.frac (4989608097322926974975786325511233955003761) (6350738905069503577598960283702105006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6350738905069503577598960283702105006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((863857293310 : Int)-1) * 6350738905069503577598960283702105006250000 < (4989608097322926974975786325511233955003761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6338007115476565176927464475724069130815535 rfl
  have hInt18 : (4989608097322926974975786325511233955003761 : Int) * 1099511627776 ≤ (863857293310 : Int) * 6350738905069503577598960283702105006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12731789592938400671495807978035875434464 rfl
  have hBridge19 : (rup (q11EdgeS002G036082P03LogArgument / pow2z q11EdgeS002G036082P03LogK)) = N3.frac (863857293310) 1099511627776 := root129_rup_cert (863857293310 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P03LogUp = N3.frac (431928646655) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863857293310 : Int) * 549755813888 = (431928646655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082P03LogArgument / pow2z q11EdgeS002G036082P03LogK)) = q11EdgeS002G036082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P03LogY_exact : logCoordinate q11EdgeS002G036082P03LogDown = q11EdgeS002G036082P03LogY := by
  have hBridge1 : q11EdgeS002G036082P03LogDown = N3.frac (863857293309) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((863857293309 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-235654334467 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082P03LogDown - (1 : Rat)) = N3.frac (-235654334467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((863857293309 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1963368921085 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082P03LogDown + (1 : Rat)) = N3.frac (1963368921085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-235654334467 : Int) * 1099511627776 * (1963368921085 : Int) = (-235654334467 : Int) * 1099511627776 * (1963368921085 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082P03LogDown - (1 : Rat)) / (q11EdgeS002G036082P03LogDown + (1 : Rat))) = N3.frac (-235654334467) (1963368921085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082P03LogDown = ((q11EdgeS002G036082P03LogDown - (1 : Rat)) / (q11EdgeS002G036082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082P03LogDown = N3.frac (-235654334467) (1963368921085) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt23 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-235654334467 : Int) * 1963368921085 = (-235654334467 : Int) * 1963368921085 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082P03LogDown = q11EdgeS002G036082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082P03LogH0 : Rat := ((592721922394338544068139285944370760822823130952970779369644637134177990439895212891113718444043301866647333880347514837179612 : Rat) / 589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125)
def q11EdgeS002G036082P03LogH1 : Rat := ((51452179296042232237924675221857588361471669121957995529573901971131575026166419218878977892758098983 : Rat) / 153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125)
def q11EdgeS002G036082P03LogH2 : Rat := ((8021783538284083357718344709976519683262478137803505010839772215629896731872 : Rat) / 39695813563441809402081797485715196822962561547573788598318269476570633078125)
def q11EdgeS002G036082P03LogH3 : Rat := ((1487779827178490778342026917924873135868840764369823 : Rat) / 10297715353470984042595364094085577163032894219533125)
def q11EdgeS002G036082P03LogH4 : Rat := ((42902789411285008870916276 : Rat) / 381626934507965218800145275)
def q11EdgeS002G036082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P03LogP1 : Rat := ((55532965353084704174089 : Rat) / 3854817520282476957577225)
def q11EdgeS002G036082P03LogP2 : Rat := ((3083910240906906162538885009473942099618979921 : Rat) / 14859618114676744650209760597526085372341838700625)
def q11EdgeS002G036082P03LogP3 : Rat := ((171258680560306323292614716255201584020543319660010909368796979466969 : Rat) / 57281116253162784129988163760050789066324042637191614138987401842093265625)
def q11EdgeS002G036082P03LogP4 : Rat := ((9510502373970492003568022545449380624057234544039654231480273300389055665378324500601166241 : Rat) / 220808250514029251122077088270791694797079604442372641238949389379333659610331453212244988375390625)
def q11EdgeS002G036082P03LogP5 : Rat := ((528146398824133160727265192731982530201923145474266238551212098502819060259648309291586109861392303243434093729449 : Rat) / 851175512704402205831015129725748035267369881243387402995465992804236998219656910988508366055008530628968830851312978515625)
def q11EdgeS002G036082P03LogP6 : Rat := ((29329535667257042959436076030568813353438714117347536176998945102251251118960614545792180045280899434471128705130302393601954191362046961 : Rat) / 3281126279208349673357017442379917694780932560344329380318513819296972923107724890527911371232815333275608314636772495064447986763849260976806640625)
theorem q11EdgeS002G036082P03LogH6_exact : hsum (q11EdgeS002G036082P03LogY ^ 2) 6 0 = q11EdgeS002G036082P03LogH6 := by
  have hBridge1 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt2 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge6 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge8 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082P03LogH5_exact : hsum (q11EdgeS002G036082P03LogY ^ 2) 5 1 = q11EdgeS002G036082P03LogH5 := by
  have hBridge1 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt2 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge6 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge8 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55532965353084704174089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3854817520282476957577225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH6)) = q11EdgeS002G036082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P03LogY ^ 2) 5 0 q11EdgeS002G036082P03LogH6 q11EdgeS002G036082P03LogH5 q11EdgeS002G036082P03LogH6_exact hBridge32
theorem q11EdgeS002G036082P03LogH4_exact : hsum (q11EdgeS002G036082P03LogY ^ 2) 4 2 = q11EdgeS002G036082P03LogH4 := by
  have hBridge1 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt2 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge6 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge8 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P03LogH4 = N3.frac (42902789411285008870916276) (381626934507965218800145275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42402992723107246533349475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55532965353084704174089 : Int) * (1 : Int) * (42402992723107246533349475 : Int) = (55532965353084704174089 : Int) * 3854817520282476957577225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH5) = N3.frac (55532965353084704174089) (42402992723107246533349475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42402992723107246533349475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381626934507965218800145275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42402992723107246533349475 + (55532965353084704174089 : Int) * 9) * (381626934507965218800145275 : Int) = (42902789411285008870916276 : Int) * 9 * 42402992723107246533349475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH5)) = N3.frac (42902789411285008870916276) (381626934507965218800145275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381626934507965218800145275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381626934507965218800145275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42902789411285008870916276 : Int) * 381626934507965218800145275 = (42902789411285008870916276 : Int) * 381626934507965218800145275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH5)) = q11EdgeS002G036082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P03LogY ^ 2) 4 1 q11EdgeS002G036082P03LogH5 q11EdgeS002G036082P03LogH4 q11EdgeS002G036082P03LogH5_exact hBridge32
theorem q11EdgeS002G036082P03LogH3_exact : hsum (q11EdgeS002G036082P03LogY ^ 2) 3 3 = q11EdgeS002G036082P03LogH3 := by
  have hBridge1 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt2 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge6 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge8 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P03LogH3 = N3.frac (1487779827178490778342026917924873135868840764369823) (10297715353470984042595364094085577163032894219533125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P03LogH4 = N3.frac (42902789411285008870916276) (381626934507965218800145275) := rfl
  have hInt19 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381626934507965218800145275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1471102193352997720370766299155082451861842031361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55532965353084704174089 : Int) * (42902789411285008870916276 : Int) * (1471102193352997720370766299155082451861842031361875 : Int) = (2382519117927579710180088395684383429571247572564 : Int) * 3854817520282476957577225 * 381626934507965218800145275 := rfl
  have hBridge23 : ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH4) = N3.frac (2382519117927579710180088395684383429571247572564) (1471102193352997720370766299155082451861842031361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1471102193352997720370766299155082451861842031361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10297715353470984042595364094085577163032894219533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1471102193352997720370766299155082451861842031361875 + (2382519117927579710180088395684383429571247572564 : Int) * 7) * (10297715353470984042595364094085577163032894219533125 : Int) = (1487779827178490778342026917924873135868840764369823 : Int) * 7 * 1471102193352997720370766299155082451861842031361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH4)) = N3.frac (1487779827178490778342026917924873135868840764369823) (10297715353470984042595364094085577163032894219533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10297715353470984042595364094085577163032894219533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10297715353470984042595364094085577163032894219533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1487779827178490778342026917924873135868840764369823 : Int) * 10297715353470984042595364094085577163032894219533125 = (1487779827178490778342026917924873135868840764369823 : Int) * 10297715353470984042595364094085577163032894219533125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH4)) = q11EdgeS002G036082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P03LogY ^ 2) 3 2 q11EdgeS002G036082P03LogH4 q11EdgeS002G036082P03LogH3 q11EdgeS002G036082P03LogH4_exact hBridge32
theorem q11EdgeS002G036082P03LogH2_exact : hsum (q11EdgeS002G036082P03LogY ^ 2) 2 4 = q11EdgeS002G036082P03LogH2 := by
  have hBridge1 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt2 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge6 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge8 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P03LogH2 = N3.frac (8021783538284083357718344709976519683262478137803505010839772215629896731872) (39695813563441809402081797485715196822962561547573788598318269476570633078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P03LogH3 = N3.frac (1487779827178490778342026917924873135868840764369823) (10297715353470984042595364094085577163032894219533125) := rfl
  have hInt19 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10297715353470984042595364094085577163032894219533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39695813563441809402081797485715196822962561547573788598318269476570633078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55532965353084704174089 : Int) * (1487779827178490778342026917924873135868840764369823 : Int) * (39695813563441809402081797485715196822962561547573788598318269476570633078125 : Int) = (82620825595721477301985212833480318669965828288747291176118320315770116247 : Int) * 3854817520282476957577225 * 10297715353470984042595364094085577163032894219533125 := rfl
  have hBridge23 : ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH3) = N3.frac (82620825595721477301985212833480318669965828288747291176118320315770116247) (39695813563441809402081797485715196822962561547573788598318269476570633078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39695813563441809402081797485715196822962561547573788598318269476570633078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39695813563441809402081797485715196822962561547573788598318269476570633078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39695813563441809402081797485715196822962561547573788598318269476570633078125 + (82620825595721477301985212833480318669965828288747291176118320315770116247 : Int) * 5) * (39695813563441809402081797485715196822962561547573788598318269476570633078125 : Int) = (8021783538284083357718344709976519683262478137803505010839772215629896731872 : Int) * 5 * 39695813563441809402081797485715196822962561547573788598318269476570633078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH3)) = N3.frac (8021783538284083357718344709976519683262478137803505010839772215629896731872) (39695813563441809402081797485715196822962561547573788598318269476570633078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39695813563441809402081797485715196822962561547573788598318269476570633078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39695813563441809402081797485715196822962561547573788598318269476570633078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8021783538284083357718344709976519683262478137803505010839772215629896731872 : Int) * 39695813563441809402081797485715196822962561547573788598318269476570633078125 = (8021783538284083357718344709976519683262478137803505010839772215629896731872 : Int) * 39695813563441809402081797485715196822962561547573788598318269476570633078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH3)) = q11EdgeS002G036082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P03LogY ^ 2) 2 3 q11EdgeS002G036082P03LogH3 q11EdgeS002G036082P03LogH2 q11EdgeS002G036082P03LogH3_exact hBridge32
theorem q11EdgeS002G036082P03LogH1_exact : hsum (q11EdgeS002G036082P03LogY ^ 2) 1 5 = q11EdgeS002G036082P03LogH1 := by
  have hBridge1 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt2 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge6 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge8 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P03LogH1 = N3.frac (51452179296042232237924675221857588361471669121957995529573901971131575026166419218878977892758098983) (153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P03LogH2 = N3.frac (8021783538284083357718344709976519683262478137803505010839772215629896731872) (39695813563441809402081797485715196822962561547573788598318269476570633078125) := rfl
  have hInt19 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39695813563441809402081797485715196822962561547573788598318269476570633078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55532965353084704174089 : Int) * (8021783538284083357718344709976519683262478137803505010839772215629896731872 : Int) * (153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 : Int) = (445473427301475228724867831304706863346280495769915403376593024505499656179853526850385578042864608 : Int) * 3854817520282476957577225 * 39695813563441809402081797485715196822962561547573788598318269476570633078125 := rfl
  have hBridge23 : ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH2) = N3.frac (445473427301475228724867831304706863346280495769915403376593024505499656179853526850385578042864608) (153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 + (445473427301475228724867831304706863346280495769915403376593024505499656179853526850385578042864608 : Int) * 3) * (153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 : Int) = (51452179296042232237924675221857588361471669121957995529573901971131575026166419218878977892758098983 : Int) * 3 * 153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH2)) = N3.frac (51452179296042232237924675221857588361471669121957995529573901971131575026166419218878977892758098983) (153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51452179296042232237924675221857588361471669121957995529573901971131575026166419218878977892758098983 : Int) * 153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 = (51452179296042232237924675221857588361471669121957995529573901971131575026166419218878977892758098983 : Int) * 153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH2)) = q11EdgeS002G036082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P03LogY ^ 2) 1 4 q11EdgeS002G036082P03LogH2 q11EdgeS002G036082P03LogH1 q11EdgeS002G036082P03LogH2_exact hBridge32
theorem q11EdgeS002G036082P03LogH0_exact : hsum (q11EdgeS002G036082P03LogY ^ 2) 0 6 = q11EdgeS002G036082P03LogH0 := by
  have hBridge1 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt2 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge6 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge8 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P03LogH0 = N3.frac (592721922394338544068139285944370760822823130952970779369644637134177990439895212891113718444043301866647333880347514837179612) (589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P03LogH1 = N3.frac (51452179296042232237924675221857588361471669121957995529573901971131575026166419218878977892758098983) (153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125) := rfl
  have hInt19 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55532965353084704174089 : Int) * (51452179296042232237924675221857588361471669121957995529573901971131575026166419218878977892758098983 : Int) * (589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 : Int) = (2857292090187815427245801044427372382535803251303309093786704120841750673672973576077420767922390140771934100387620725851487 : Int) * 3854817520282476957577225 * 153020117606222271027599422171658644494376165878564240378591926839878226109959697076085776944145703125 := rfl
  have hBridge23 : ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH1) = N3.frac (2857292090187815427245801044427372382535803251303309093786704120841750673672973576077420767922390140771934100387620725851487) (589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 + (2857292090187815427245801044427372382535803251303309093786704120841750673672973576077420767922390140771934100387620725851487 : Int) * 1) * (589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 : Int) = (592721922394338544068139285944370760822823130952970779369644637134177990439895212891113718444043301866647333880347514837179612 : Int) * 1 * 589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH1)) = N3.frac (592721922394338544068139285944370760822823130952970779369644637134177990439895212891113718444043301866647333880347514837179612) (589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (592721922394338544068139285944370760822823130952970779369644637134177990439895212891113718444043301866647333880347514837179612 : Int) * 589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 = (592721922394338544068139285944370760822823130952970779369644637134177990439895212891113718444043301866647333880347514837179612 : Int) * 589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P03LogY ^ 2) * q11EdgeS002G036082P03LogH1)) = q11EdgeS002G036082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P03LogY ^ 2) 0 5 q11EdgeS002G036082P03LogH1 q11EdgeS002G036082P03LogH0 q11EdgeS002G036082P03LogH1_exact hBridge32
theorem q11EdgeS002G036082P03LogP0_exact : (q11EdgeS002G036082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P03LogP0 := by
  have hBridge1 : q11EdgeS002G036082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082P03LogP1_exact : (q11EdgeS002G036082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P03LogP1 := by
  have hBridge1 : q11EdgeS002G036082P03LogP1 = N3.frac (55532965353084704174089) (3854817520282476957577225) := rfl
  have hBridge2 : q11EdgeS002G036082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt4 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge8 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge10 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55532965353084704174089 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1 * 3854817520282476957577225 := rfl
  have hBridge15 : (q11EdgeS002G036082P03LogP0 * (q11EdgeS002G036082P03LogY ^ 2)) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55532965353084704174089 : Int) * 3854817520282476957577225 = (55532965353084704174089 : Int) * 3854817520282476957577225 := rfl
  have hBridge19 : (q11EdgeS002G036082P03LogP0 * (q11EdgeS002G036082P03LogY ^ 2)) = q11EdgeS002G036082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P03LogY ^ 2) 0 q11EdgeS002G036082P03LogP0 q11EdgeS002G036082P03LogP1 q11EdgeS002G036082P03LogP0_exact hBridge19
theorem q11EdgeS002G036082P03LogP2_exact : (q11EdgeS002G036082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P03LogP2 := by
  have hBridge1 : q11EdgeS002G036082P03LogP2 = N3.frac (3083910240906906162538885009473942099618979921) (14859618114676744650209760597526085372341838700625) := rfl
  have hBridge2 : q11EdgeS002G036082P03LogP1 = N3.frac (55532965353084704174089) (3854817520282476957577225) := rfl
  have hBridge3 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt4 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge8 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge10 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge9.trans hBridge8
  have hInt11 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14859618114676744650209760597526085372341838700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55532965353084704174089 : Int) * (55532965353084704174089 : Int) * (14859618114676744650209760597526085372341838700625 : Int) = (3083910240906906162538885009473942099618979921 : Int) * 3854817520282476957577225 * 3854817520282476957577225 := rfl
  have hBridge15 : (q11EdgeS002G036082P03LogP1 * (q11EdgeS002G036082P03LogY ^ 2)) = N3.frac (3083910240906906162538885009473942099618979921) (14859618114676744650209760597526085372341838700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14859618114676744650209760597526085372341838700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14859618114676744650209760597526085372341838700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3083910240906906162538885009473942099618979921 : Int) * 14859618114676744650209760597526085372341838700625 = (3083910240906906162538885009473942099618979921 : Int) * 14859618114676744650209760597526085372341838700625 := rfl
  have hBridge19 : (q11EdgeS002G036082P03LogP1 * (q11EdgeS002G036082P03LogY ^ 2)) = q11EdgeS002G036082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P03LogY ^ 2) 1 q11EdgeS002G036082P03LogP1 q11EdgeS002G036082P03LogP2 q11EdgeS002G036082P03LogP1_exact hBridge19
theorem q11EdgeS002G036082P03LogP3_exact : (q11EdgeS002G036082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P03LogP3 := by
  have hBridge1 : q11EdgeS002G036082P03LogP3 = N3.frac (171258680560306323292614716255201584020543319660010909368796979466969) (57281116253162784129988163760050789066324042637191614138987401842093265625) := rfl
  have hBridge2 : q11EdgeS002G036082P03LogP2 = N3.frac (3083910240906906162538885009473942099618979921) (14859618114676744650209760597526085372341838700625) := rfl
  have hBridge3 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt4 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge8 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge10 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge9.trans hBridge8
  have hInt11 : (14859618114676744650209760597526085372341838700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57281116253162784129988163760050789066324042637191614138987401842093265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3083910240906906162538885009473942099618979921 : Int) * (55532965353084704174089 : Int) * (57281116253162784129988163760050789066324042637191614138987401842093265625 : Int) = (171258680560306323292614716255201584020543319660010909368796979466969 : Int) * 14859618114676744650209760597526085372341838700625 * 3854817520282476957577225 := rfl
  have hBridge15 : (q11EdgeS002G036082P03LogP2 * (q11EdgeS002G036082P03LogY ^ 2)) = N3.frac (171258680560306323292614716255201584020543319660010909368796979466969) (57281116253162784129988163760050789066324042637191614138987401842093265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57281116253162784129988163760050789066324042637191614138987401842093265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57281116253162784129988163760050789066324042637191614138987401842093265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171258680560306323292614716255201584020543319660010909368796979466969 : Int) * 57281116253162784129988163760050789066324042637191614138987401842093265625 = (171258680560306323292614716255201584020543319660010909368796979466969 : Int) * 57281116253162784129988163760050789066324042637191614138987401842093265625 := rfl
  have hBridge19 : (q11EdgeS002G036082P03LogP2 * (q11EdgeS002G036082P03LogY ^ 2)) = q11EdgeS002G036082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P03LogY ^ 2) 2 q11EdgeS002G036082P03LogP2 q11EdgeS002G036082P03LogP3 q11EdgeS002G036082P03LogP2_exact hBridge19
theorem q11EdgeS002G036082P03LogP4_exact : (q11EdgeS002G036082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P03LogP4 := by
  have hBridge1 : q11EdgeS002G036082P03LogP4 = N3.frac (9510502373970492003568022545449380624057234544039654231480273300389055665378324500601166241) (220808250514029251122077088270791694797079604442372641238949389379333659610331453212244988375390625) := rfl
  have hBridge2 : q11EdgeS002G036082P03LogP3 = N3.frac (171258680560306323292614716255201584020543319660010909368796979466969) (57281116253162784129988163760050789066324042637191614138987401842093265625) := rfl
  have hBridge3 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt4 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge8 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge10 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge9.trans hBridge8
  have hInt11 : (57281116253162784129988163760050789066324042637191614138987401842093265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (220808250514029251122077088270791694797079604442372641238949389379333659610331453212244988375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171258680560306323292614716255201584020543319660010909368796979466969 : Int) * (55532965353084704174089 : Int) * (220808250514029251122077088270791694797079604442372641238949389379333659610331453212244988375390625 : Int) = (9510502373970492003568022545449380624057234544039654231480273300389055665378324500601166241 : Int) * 57281116253162784129988163760050789066324042637191614138987401842093265625 * 3854817520282476957577225 := rfl
  have hBridge15 : (q11EdgeS002G036082P03LogP3 * (q11EdgeS002G036082P03LogY ^ 2)) = N3.frac (9510502373970492003568022545449380624057234544039654231480273300389055665378324500601166241) (220808250514029251122077088270791694797079604442372641238949389379333659610331453212244988375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (220808250514029251122077088270791694797079604442372641238949389379333659610331453212244988375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (220808250514029251122077088270791694797079604442372641238949389379333659610331453212244988375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9510502373970492003568022545449380624057234544039654231480273300389055665378324500601166241 : Int) * 220808250514029251122077088270791694797079604442372641238949389379333659610331453212244988375390625 = (9510502373970492003568022545449380624057234544039654231480273300389055665378324500601166241 : Int) * 220808250514029251122077088270791694797079604442372641238949389379333659610331453212244988375390625 := rfl
  have hBridge19 : (q11EdgeS002G036082P03LogP3 * (q11EdgeS002G036082P03LogY ^ 2)) = q11EdgeS002G036082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P03LogY ^ 2) 3 q11EdgeS002G036082P03LogP3 q11EdgeS002G036082P03LogP4 q11EdgeS002G036082P03LogP3_exact hBridge19
theorem q11EdgeS002G036082P03LogP5_exact : (q11EdgeS002G036082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P03LogP5 := by
  have hBridge1 : q11EdgeS002G036082P03LogP5 = N3.frac (528146398824133160727265192731982530201923145474266238551212098502819060259648309291586109861392303243434093729449) (851175512704402205831015129725748035267369881243387402995465992804236998219656910988508366055008530628968830851312978515625) := rfl
  have hBridge2 : q11EdgeS002G036082P03LogP4 = N3.frac (9510502373970492003568022545449380624057234544039654231480273300389055665378324500601166241) (220808250514029251122077088270791694797079604442372641238949389379333659610331453212244988375390625) := rfl
  have hBridge3 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt4 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge8 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge10 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge9.trans hBridge8
  have hInt11 : (220808250514029251122077088270791694797079604442372641238949389379333659610331453212244988375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (851175512704402205831015129725748035267369881243387402995465992804236998219656910988508366055008530628968830851312978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9510502373970492003568022545449380624057234544039654231480273300389055665378324500601166241 : Int) * (55532965353084704174089 : Int) * (851175512704402205831015129725748035267369881243387402995465992804236998219656910988508366055008530628968830851312978515625 : Int) = (528146398824133160727265192731982530201923145474266238551212098502819060259648309291586109861392303243434093729449 : Int) * 220808250514029251122077088270791694797079604442372641238949389379333659610331453212244988375390625 * 3854817520282476957577225 := rfl
  have hBridge15 : (q11EdgeS002G036082P03LogP4 * (q11EdgeS002G036082P03LogY ^ 2)) = N3.frac (528146398824133160727265192731982530201923145474266238551212098502819060259648309291586109861392303243434093729449) (851175512704402205831015129725748035267369881243387402995465992804236998219656910988508366055008530628968830851312978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (851175512704402205831015129725748035267369881243387402995465992804236998219656910988508366055008530628968830851312978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (851175512704402205831015129725748035267369881243387402995465992804236998219656910988508366055008530628968830851312978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (528146398824133160727265192731982530201923145474266238551212098502819060259648309291586109861392303243434093729449 : Int) * 851175512704402205831015129725748035267369881243387402995465992804236998219656910988508366055008530628968830851312978515625 = (528146398824133160727265192731982530201923145474266238551212098502819060259648309291586109861392303243434093729449 : Int) * 851175512704402205831015129725748035267369881243387402995465992804236998219656910988508366055008530628968830851312978515625 := rfl
  have hBridge19 : (q11EdgeS002G036082P03LogP4 * (q11EdgeS002G036082P03LogY ^ 2)) = q11EdgeS002G036082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P03LogY ^ 2) 4 q11EdgeS002G036082P03LogP4 q11EdgeS002G036082P03LogP5 q11EdgeS002G036082P03LogP4_exact hBridge19
theorem q11EdgeS002G036082P03LogP6_exact : (q11EdgeS002G036082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P03LogP6 := by
  have hBridge1 : q11EdgeS002G036082P03LogP6 = N3.frac (29329535667257042959436076030568813353438714117347536176998945102251251118960614545792180045280899434471128705130302393601954191362046961) (3281126279208349673357017442379917694780932560344329380318513819296972923107724890527911371232815333275608314636772495064447986763849260976806640625) := rfl
  have hBridge2 : q11EdgeS002G036082P03LogP5 = N3.frac (528146398824133160727265192731982530201923145474266238551212098502819060259648309291586109861392303243434093729449) (851175512704402205831015129725748035267369881243387402995465992804236998219656910988508366055008530628968830851312978515625) := rfl
  have hBridge3 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hInt4 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge8 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge10 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge9.trans hBridge8
  have hInt11 : (851175512704402205831015129725748035267369881243387402995465992804236998219656910988508366055008530628968830851312978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3281126279208349673357017442379917694780932560344329380318513819296972923107724890527911371232815333275608314636772495064447986763849260976806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (528146398824133160727265192731982530201923145474266238551212098502819060259648309291586109861392303243434093729449 : Int) * (55532965353084704174089 : Int) * (3281126279208349673357017442379917694780932560344329380318513819296972923107724890527911371232815333275608314636772495064447986763849260976806640625 : Int) = (29329535667257042959436076030568813353438714117347536176998945102251251118960614545792180045280899434471128705130302393601954191362046961 : Int) * 851175512704402205831015129725748035267369881243387402995465992804236998219656910988508366055008530628968830851312978515625 * 3854817520282476957577225 := rfl
  have hBridge15 : (q11EdgeS002G036082P03LogP5 * (q11EdgeS002G036082P03LogY ^ 2)) = N3.frac (29329535667257042959436076030568813353438714117347536176998945102251251118960614545792180045280899434471128705130302393601954191362046961) (3281126279208349673357017442379917694780932560344329380318513819296972923107724890527911371232815333275608314636772495064447986763849260976806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3281126279208349673357017442379917694780932560344329380318513819296972923107724890527911371232815333275608314636772495064447986763849260976806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3281126279208349673357017442379917694780932560344329380318513819296972923107724890527911371232815333275608314636772495064447986763849260976806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29329535667257042959436076030568813353438714117347536176998945102251251118960614545792180045280899434471128705130302393601954191362046961 : Int) * 3281126279208349673357017442379917694780932560344329380318513819296972923107724890527911371232815333275608314636772495064447986763849260976806640625 = (29329535667257042959436076030568813353438714117347536176998945102251251118960614545792180045280899434471128705130302393601954191362046961 : Int) * 3281126279208349673357017442379917694780932560344329380318513819296972923107724890527911371232815333275608314636772495064447986763849260976806640625 := rfl
  have hBridge19 : (q11EdgeS002G036082P03LogP5 * (q11EdgeS002G036082P03LogY ^ 2)) = q11EdgeS002G036082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P03LogY ^ 2) 5 q11EdgeS002G036082P03LogP5 q11EdgeS002G036082P03LogP6 q11EdgeS002G036082P03LogP5_exact hBridge19
def q11EdgeS002G036082P03LogPositive : QI := ⟨((1259029391611 : Rat) / 1099511627776), ((629514695809 : Rat) / 549755813888)⟩
theorem q11EdgeS002G036082P03LogPositive_exact : logPos q11EdgeS002G036082P03LogArgument q11EdgeS002G036082P03LogK = q11EdgeS002G036082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082P03LogArgument q11EdgeS002G036082P03LogK q11EdgeS002G036082P03LogDown q11EdgeS002G036082P03LogUp q11EdgeS002G036082P03LogY q11EdgeS002G036082P03LogH0 q11EdgeS002G036082P03LogP6 q11EdgeS002G036082P03LogPositive
    q11EdgeS002G036082P03LogDown_exact q11EdgeS002G036082P03LogUp_exact q11EdgeS002G036082P03LogY_exact q11EdgeS002G036082P03LogH0_exact q11EdgeS002G036082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P03LogDown = N3.frac (863857293309) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082P03LogUp = N3.frac (431928646655) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G036082P03LogY = N3.frac (-235654334467) (1963368921085) := rfl
  have hBridge7 : q11EdgeS002G036082P03LogH0 = N3.frac (592721922394338544068139285944370760822823130952970779369644637134177990439895212891113718444043301866647333880347514837179612) (589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125) := rfl
  have hBridge8 : q11EdgeS002G036082P03LogP6 = N3.frac (29329535667257042959436076030568813353438714117347536176998945102251251118960614545792180045280899434471128705130302393601954191362046961) (3281126279208349673357017442379917694780932560344329380318513819296972923107724890527911371232815333275608314636772495064447986763849260976806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (863857293309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 863857293308 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1963368921085 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1963368921084 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-235654334467 : Int) * 1 < (0 : Int) * 1963368921085 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235654334466 rfl
  have hBridge16 : q11EdgeS002G036082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G036082P03LogY) = N3.frac (235654334467) (1963368921085) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-235654334467) (1963368921085))
  have hInt18 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-235654334467 : Int) * (592721922394338544068139285944370760822823130952970779369644637134177990439895212891113718444043301866647333880347514837179612 : Int) * (1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625 : Int) = (-139677490145838672731063114128277299226796822228775516488851900746150428516232994959074682258344647081913956250173234219632969333201286804 : Int) * 1963368921085 * 589864630304150728640893484899943388440287327701667470275857933013336239766222239315036297676120911725875399779959894111328125 := rfl
  have hBridge22 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogH0) = N3.frac (-139677490145838672731063114128277299226796822228775516488851900746150428516232994959074682258344647081913956250173234219632969333201286804) (1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-139677490145838672731063114128277299226796822228775516488851900746150428516232994959074682258344647081913956250173234219632969333201286804 : Int) * (1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625 : Int) = (-279354980291677345462126228256554598453593644457551032977703801492300857032465989918149364516689294163827912500346468439265938666402573608 : Int) * 1 * 1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogH0)) = N3.frac (-279354980291677345462126228256554598453593644457551032977703801492300857032465989918149364516689294163827912500346468439265938666402573608) (1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3281126279208349673357017442379917694780932560344329380318513819296972923107724890527911371232815333275608314636772495064447986763849260976806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6442061362752937966102379505858985159073139896433392631533827111043760381248472483544785085015875547240375795655455227301288731313639084205607447212569580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235654334467 : Int) * (29329535667257042959436076030568813353438714117347536176998945102251251118960614545792180045280899434471128705130302393601954191362046961 : Int) * (6442061362752937966102379505858985159073139896433392631533827111043760381248472483544785085015875547240375795655455227301288731313639084205607447212569580078125 : Int) = (6911632207893597222024336574613704858250542621195810977132891921432087845856752665573975683863708280297450513133780899078725593876044336837254904787 : Int) * 1963368921085 * 3281126279208349673357017442379917694780932560344329380318513819296972923107724890527911371232815333275608314636772495064447986763849260976806640625 := rfl
  have hBridge32 : ((-q11EdgeS002G036082P03LogY) * q11EdgeS002G036082P03LogP6) = N3.frac (6911632207893597222024336574613704858250542621195810977132891921432087845856752665573975683863708280297450513133780899078725593876044336837254904787) (6442061362752937966102379505858985159073139896433392631533827111043760381248472483544785085015875547240375795655455227301288731313639084205607447212569580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1963368921085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-235654334467 : Int) * (-235654334467 : Int) * (3854817520282476957577225 : Int) = (55532965353084704174089 : Int) * 1963368921085 * 1963368921085 := rfl
  have hBridge37 : (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) = N3.frac (55532965353084704174089) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G036082P03LogY ^ 2) = (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogY) := pow_two q11EdgeS002G036082P03LogY
  have hBridge39 : (q11EdgeS002G036082P03LogY ^ 2) = N3.frac (55532965353084704174089) (3854817520282476957577225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3854817520282476957577225 - (55532965353084704174089 : Int) * 1) * (3854817520282476957577225 : Int) = (3799284554929392253403136 : Int) * 1 * 3854817520282476957577225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G036082P03LogY ^ 2)) = N3.frac (3799284554929392253403136) (3854817520282476957577225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6442061362752937966102379505858985159073139896433392631533827111043760381248472483544785085015875547240375795655455227301288731313639084205607447212569580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3854817520282476957577225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6349256251076992996166721218409499699959801893845699785658529041829958956733427518426569773323516152916697681818310844921966933893271281247217883545600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3799284554929392253403136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6911632207893597222024336574613704858250542621195810977132891921432087845856752665573975683863708280297450513133780899078725593876044336837254904787 : Int) * 3854817520282476957577225 * (6349256251076992996166721218409499699959801893845699785658529041829958956733427518426569773323516152916697681818310844921966933893271281247217883545600000000000 : Int) = (6911632207893597222024336574613704858250542621195810977132891921432087845856752665573975683863708280297450513133780899078725593876044336837254904787 : Int) * 6442061362752937966102379505858985159073139896433392631533827111043760381248472483544785085015875547240375795655455227301288731313639084205607447212569580078125 * (3799284554929392253403136 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G036082P03LogY) * q11EdgeS002G036082P03LogP6) / ((1 : Rat) - (q11EdgeS002G036082P03LogY ^ 2))) = N3.frac (6911632207893597222024336574613704858250542621195810977132891921432087845856752665573975683863708280297450513133780899078725593876044336837254904787) (6349256251076992996166721218409499699959801893845699785658529041829958956733427518426569773323516152916697681818310844921966933893271281247217883545600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6349256251076992996166721218409499699959801893845699785658529041829958956733427518426569773323516152916697681818310844921966933893271281247217883545600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3174628125538496498083360609204749849979900946922849892829264520914979478366713759213284886661758076458348840909155422460983466946635640623608941772800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6911632207893597222024336574613704858250542621195810977132891921432087845856752665573975683863708280297450513133780899078725593876044336837254904787 : Int) * (3174628125538496498083360609204749849979900946922849892829264520914979478366713759213284886661758076458348840909155422460983466946635640623608941772800000000000 : Int) = (6911632207893597222024336574613704858250542621195810977132891921432087845856752665573975683863708280297450513133780899078725593876044336837254904787 : Int) * 1 * 6349256251076992996166721218409499699959801893845699785658529041829958956733427518426569773323516152916697681818310844921966933893271281247217883545600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G036082P03LogY) * q11EdgeS002G036082P03LogP6) / ((1 : Rat) - (q11EdgeS002G036082P03LogY ^ 2)))) = N3.frac (6911632207893597222024336574613704858250542621195810977132891921432087845856752665573975683863708280297450513133780899078725593876044336837254904787) (3174628125538496498083360609204749849979900946922849892829264520914979478366713759213284886661758076458348840909155422460983466946635640623608941772800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G036082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G036082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G036082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G036082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((431928646655 : Int) * 1099511627776 - (863857293309 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G036082P03LogUp - q11EdgeS002G036082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (863857293309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (863857293309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (863857293309 : Int) = (1 : Int) * 1099511627776 * (863857293309 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G036082P03LogUp - q11EdgeS002G036082P03LogDown) / q11EdgeS002G036082P03LogDown) = N3.frac (1) (863857293309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3174628125538496498083360609204749849979900946922849892829264520914979478366713759213284886661758076458348840909155422460983466946635640623608941772800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (48889273133292846070483753381753147689690474582611888349570673622090683966847391891884587254591074377458572150000993505899145390978188865603577703301120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-279354980291677345462126228256554598453593644457551032977703801492300857032465989918149364516689294163827912500346468439265938666402573608 : Int) * 3174628125538496498083360609204749849979900946922849892829264520914979478366713759213284886661758076458348840909155422460983466946635640623608941772800000000000 - (6911632207893597222024336574613704858250542621195810977132891921432087845856752665573975683863708280297450513133780899078725593876044336837254904787 : Int) * 1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625) * (48889273133292846070483753381753147689690474582611888349570673622090683966847391891884587254591074377458572150000993505899145390978188865603577703301120000000000 : Int) = (-11792767355270600335986548348290026949386627483804518978922047980719463470151211568559296920935590818021733495231355039955197612408891207021047389151252911511883 : Int) * 1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625 * 3174628125538496498083360609204749849979900946922849892829264520914979478366713759213284886661758076458348840909155422460983466946635640623608941772800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P03LogY) * q11EdgeS002G036082P03LogP6) / ((1 : Rat) - (q11EdgeS002G036082P03LogY ^ 2))))) = N3.frac (-11792767355270600335986548348290026949386627483804518978922047980719463470151211568559296920935590818021733495231355039955197612408891207021047389151252911511883) (48889273133292846070483753381753147689690474582611888349570673622090683966847391891884587254591074377458572150000993505899145390978188865603577703301120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G036082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (48889273133292846070483753381753147689690474582611888349570673622090683966847391891884587254591074377458572150000993505899145390978188865603577703301120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2387171539711564749535339520593415414535667704229096110818880547953646678068720307220927112040579803586844343261767261030231708543856878203299692544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11792767355270600335986548348290026949386627483804518978922047980719463470151211568559296920935590818021733495231355039955197612408891207021047389151252911511883 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 48889273133292846070483753381753147689690474582611888349570673622090683966847391891884587254591074377458572150000993505899145390978188865603577703301120000000000) * (2387171539711564749535339520593415414535667704229096110818880547953646678068720307220927112040579803586844343261767261030231708543856878203299692544000000000000000000000 : Int) = (2733503726008956969895557470238498259839496112589285102112981483536701158324859917596146670257492389689465996198881734225198479636737112396205721975300889513945933664321 : Int) * 48889273133292846070483753381753147689690474582611888349570673622090683966847391891884587254591074377458572150000993505899145390978188865603577703301120000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P03LogY) * q11EdgeS002G036082P03LogP6) / ((1 : Rat) - (q11EdgeS002G036082P03LogY ^ 2))))) + ((q11EdgeS002G036082P03LogK : Rat) * L2.lo)) = N3.frac (2733503726008956969895557470238498259839496112589285102112981483536701158324859917596146670257492389689465996198881734225198479636737112396205721975300889513945933664321) (2387171539711564749535339520593415414535667704229096110818880547953646678068720307220927112040579803586844343261767261030231708543856878203299692544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3174628125538496498083360609204749849979900946922849892829264520914979478366713759213284886661758076458348840909155422460983466946635640623608941772800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (244446365666464230352418766908765738448452372913059441747853368110453419834236959459422936272955371887292860750004967529495726954890944328017888516505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-279354980291677345462126228256554598453593644457551032977703801492300857032465989918149364516689294163827912500346468439265938666402573608 : Int) * 3174628125538496498083360609204749849979900946922849892829264520914979478366713759213284886661758076458348840909155422460983466946635640623608941772800000000000 + (6911632207893597222024336574613704858250542621195810977132891921432087845856752665573975683863708280297450513133780899078725593876044336837254904787 : Int) * 1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625) * (244446365666464230352418766908765738448452372913059441747853368110453419834236959459422936272955371887292860750004967529495726954890944328017888516505600000000000 : Int) = (-58963836775288610319917127769258386914442626870852011330946085013118851994855516314534544694179561834793656400990967820753385803586332293648326117883327302222217 : Int) * 1158121882786462811488887649858407589739585991537020693870952497263132175986138630630295485185978407223238508943122903705929145657666015625 * 3174628125538496498083360609204749849979900946922849892829264520914979478366713759213284886661758076458348840909155422460983466946635640623608941772800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P03LogY) * q11EdgeS002G036082P03LogP6) / ((1 : Rat) - (q11EdgeS002G036082P03LogY ^ 2))))) = N3.frac (-58963836775288610319917127769258386914442626870852011330946085013118851994855516314534544694179561834793656400990967820753385803586332293648326117883327302222217) (244446365666464230352418766908765738448452372913059441747853368110453419834236959459422936272955371887292860750004967529495726954890944328017888516505600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (244446365666464230352418766908765738448452372913059441747853368110453419834236959459422936272955371887292860750004967529495726954890944328017888516505600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (863857293309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (81482121888821410117472922302921912816150790971019813915951122703484473278078986486474312090985123962430953583334989176498575651630314776005962838835200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-58963836775288610319917127769258386914442626870852011330946085013118851994855516314534544694179561834793656400990967820753385803586332293648326117883327302222217 : Int) * 863857293309 + (1 : Int) * 244446365666464230352418766908765738448452372913059441747853368110453419834236959459422936272955371887292860750004967529495726954890944328017888516505600000000000) * (81482121888821410117472922302921912816150790971019813915951122703484473278078986486474312090985123962430953583334989176498575651630314776005962838835200000000000 : Int) = (-19654612258335213182453446323050763320071142226216311555537643405611213778525960353451458588150438255910722591988306994385770068065478626937250827228309100740739 : Int) * 244446365666464230352418766908765738448452372913059441747853368110453419834236959459422936272955371887292860750004967529495726954890944328017888516505600000000000 * 863857293309 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P03LogY) * q11EdgeS002G036082P03LogP6) / ((1 : Rat) - (q11EdgeS002G036082P03LogY ^ 2))))) + ((q11EdgeS002G036082P03LogUp - q11EdgeS002G036082P03LogDown) / q11EdgeS002G036082P03LogDown)) = N3.frac (-19654612258335213182453446323050763320071142226216311555537643405611213778525960353451458588150438255910722591988306994385770068065478626937250827228309100740739) (81482121888821410117472922302921912816150790971019813915951122703484473278078986486474312090985123962430953583334989176498575651630314776005962838835200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G036082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (81482121888821410117472922302921912816150790971019813915951122703484473278078986486474312090985123962430953583334989176498575651630314776005962838835200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (795723846570521583178446506864471804845222568076365370272960182651215559356240102406975704013526601195614781087255753676743902847952292734433230848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19654612258335213182453446323050763320071142226216311555537643405611213778525960353451458588150438255910722591988306994385770068065478626937250827228309100740739 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 81482121888821410117472922302921912816150790971019813915951122703484473278078986486474312090985123962430953583334989176498575651630314776005962838835200000000000) * (795723846570521583178446506864471804845222568076365370272960182651215559356240102406975704013526601195614781087255753676743902847952292734433230848000000000000000000000 : Int) = (911167908674038267742078061380380843277958822276477819535363015451653624710740687111030060918822701645496951769216323388846314759602572912512831537278418718168285756053 : Int) * 81482121888821410117472922302921912816150790971019813915951122703484473278078986486474312090985123962430953583334989176498575651630314776005962838835200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P03LogY) * q11EdgeS002G036082P03LogP6) / ((1 : Rat) - (q11EdgeS002G036082P03LogY ^ 2))))) + ((q11EdgeS002G036082P03LogUp - q11EdgeS002G036082P03LogDown) / q11EdgeS002G036082P03LogDown)) + ((q11EdgeS002G036082P03LogK : Rat) * L2.hi)) = N3.frac (911167908674038267742078061380380843277958822276477819535363015451653624710740687111030060918822701645496951769216323388846314759602572912512831537278418718168285756053) (795723846570521583178446506864471804845222568076365370272960182651215559356240102406975704013526601195614781087255753676743902847952292734433230848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2387171539711564749535339520593415414535667704229096110818880547953646678068720307220927112040579803586844343261767261030231708543856878203299692544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1259029391611 : Int) * 2387171539711564749535339520593415414535667704229096110818880547953646678068720307220927112040579803586844343261767261030231708543856878203299692544000000000000000000000 ≤ (2733503726008956969895557470238498259839496112589285102112981483536701158324859917596146670257492389689465996198881734225198479636737112396205721975300889513945933664321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1723892897492911255835681562436703533449060591649236721823547909319316553631578360231359593758367540614202257291333415736015544383882538852702248475422976113699083780096 rfl
  have hInt115 : (2733503726008956969895557470238498259839496112589285102112981483536701158324859917596146670257492389689465996198881734225198479636737112396205721975300889513945933664321 : Int) * 1099511627776 < ((1259029391611 : Int)+1) * 2387171539711564749535339520593415414535667704229096110818880547953646678068720307220927112040579803586844343261767261030231708543856878203299692544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663278642218653493699657958156711881086607112579859388995332638634330124437141946989567518282212262972642085970433845294216164159974339350597444068577023886300916219903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P03LogY) * q11EdgeS002G036082P03LogP6) / ((1 : Rat) - (q11EdgeS002G036082P03LogY ^ 2))))) + ((q11EdgeS002G036082P03LogK : Rat) * L2.lo))) = N3.frac (1259029391611) 1099511627776 := root129_rdn_cert (1259029391611 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (795723846570521583178446506864471804845222568076365370272960182651215559356240102406975704013526601195614781087255753676743902847952292734433230848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1259029391618 : Int)-1) * 795723846570521583178446506864471804845222568076365370272960182651215559356240102406975704013526601195614781087255753676743902847952292734433230848000000000000000000000 < (911167908674038267742078061380380843277958822276477819535363015451653624710740687111030060918822701645496951769216323388846314759602572912512831537278418718168285756053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622684800880394712446231777025529569765359141914165125290392934825781730048967163872529041821684499636953473426745259857950294200948660174705588512519256737348874928127 rfl
  have hInt119 : (911167908674038267742078061380380843277958822276477819535363015451653624710740687111030060918822701645496951769216323388846314759602572912512831537278418718168285756053 : Int) * 1099511627776 ≤ (1259029391618 : Int) * 795723846570521583178446506864471804845222568076365370272960182651215559356240102406975704013526601195614781087255753676743902847952292734433230848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173039045690126870732214729838942235079863426162200244982567247825433829307272938534446662191842101558661307660510493818793608647003632559727642335480743262651125071872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P03LogY) * q11EdgeS002G036082P03LogP6) / ((1 : Rat) - (q11EdgeS002G036082P03LogY ^ 2))))) + ((q11EdgeS002G036082P03LogUp - q11EdgeS002G036082P03LogDown) / q11EdgeS002G036082P03LogDown)) + ((q11EdgeS002G036082P03LogK : Rat) * L2.hi))) = N3.frac (1259029391618) 1099511627776 := root129_rup_cert (1259029391618 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G036082P03LogPositive.lo = N3.frac (1259029391611) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G036082P03LogPositive.hi = N3.frac (629514695809) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1259029391611 : Int) * 1099511627776 = (1259029391611 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P03LogY) * q11EdgeS002G036082P03LogP6) / ((1 : Rat) - (q11EdgeS002G036082P03LogY ^ 2))))) + ((q11EdgeS002G036082P03LogK : Rat) * L2.lo))) = q11EdgeS002G036082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1259029391618 : Int) * 549755813888 = (629514695809 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G036082P03LogY * q11EdgeS002G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P03LogY) * q11EdgeS002G036082P03LogP6) / ((1 : Rat) - (q11EdgeS002G036082P03LogY ^ 2))))) + ((q11EdgeS002G036082P03LogUp - q11EdgeS002G036082P03LogDown) / q11EdgeS002G036082P03LogDown)) + ((q11EdgeS002G036082P03LogK : Rat) * L2.hi))) = q11EdgeS002G036082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G036082P03LogValue : QI := ⟨((1259029391611 : Rat) / 1099511627776), ((629514695809 : Rat) / 549755813888)⟩
theorem q11EdgeS002G036082P03LogValue_exact : logI q11EdgeS002G036082P03LogArgument = q11EdgeS002G036082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082P03LogArgument q11EdgeS002G036082P03LogK q11EdgeS002G036082P03LogPositive q11EdgeS002G036082P03LogValue q11EdgeS002G036082P03LogK_exact q11EdgeS002G036082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P03LogArgument = N3.frac (4989608097322926974975786325511233955003761) (1587684726267375894399740070925526251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1587684726267375894399740070925526251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1587684726267375894399740070925526251562499 rfl
  have hInt7 : (0 : Int) * 1587684726267375894399740070925526251562500 < (4989608097322926974975786325511233955003761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4989608097322926974975786325511233955003760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P03LogPositive.lo = N3.frac (1259029391611) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G036082P03LogPositive.hi = N3.frac (629514695809) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G036082P03LogValue.lo = N3.frac (1259029391611) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G036082P03LogValue.hi = N3.frac (629514695809) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1259029391611 : Int) * 1099511627776 = (1259029391611 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G036082P03LogPositive.lo = q11EdgeS002G036082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (629514695809 : Int) * 549755813888 = (629514695809 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G036082P03LogPositive.hi = q11EdgeS002G036082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082P03AtanMagnitude : Rat := ((739657312311349046477 : Rat) / 85486607412500000000)
def q11EdgeS002G036082P03AtanReduced : Rat := ((85486607412500000000 : Rat) / 739657312311349046477)
def q11EdgeS002G036082P03AtanRatio : Rat := ((85486607412500000000 : Rat) / 739657312311349046477)
def q11EdgeS002G036082P03AtanDown : Rat := ((127077117071 : Rat) / 1099511627776)
def q11EdgeS002G036082P03AtanUp : Rat := ((7942319817 : Rat) / 68719476736)
def q11EdgeS002G036082P03AtanIndex : Nat := 0
theorem q11EdgeS002G036082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082P03AtanArgument = q11EdgeS002G036082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082P03AtanArgument = N3.frac (739657312311349046477) (85486607412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (85486607412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85486607412499999999 rfl
  have hInt5 : (0 : Int) * 85486607412500000000 ≤ (739657312311349046477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739657312311349046477 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082P03AtanMagnitude = N3.frac (739657312311349046477) (85486607412500000000) := rfl
  have hInt8 : (85486607412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85486607412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (739657312311349046477 : Int) * 85486607412500000000 = (739657312311349046477 : Int) * 85486607412500000000 := rfl
  have hBridge11 : q11EdgeS002G036082P03AtanArgument = q11EdgeS002G036082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082P03AtanMagnitude = q11EdgeS002G036082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G036082P03AtanMagnitude = N3.frac (739657312311349046477) (85486607412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (85486607412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85486607412499999999 rfl
  have hInt5 : (1 : Int) * 85486607412500000000 < (739657312311349046477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654170704898849046476 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (85486607412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (739657312311349046477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (739657312311349046477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 85486607412500000000 * (739657312311349046477 : Int) = (85486607412500000000 : Int) * 1 * (739657312311349046477 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082P03AtanMagnitude) = N3.frac (85486607412500000000) (739657312311349046477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082P03AtanReduced = N3.frac (85486607412500000000) (739657312311349046477) := rfl
  have hInt14 : (739657312311349046477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (739657312311349046477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (85486607412500000000 : Int) * 739657312311349046477 = (85486607412500000000 : Int) * 739657312311349046477 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082P03AtanMagnitude) = q11EdgeS002G036082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082P03AtanIndex_exact : atIdx q11EdgeS002G036082P03AtanReduced = q11EdgeS002G036082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G036082P03AtanReduced = N3.frac (85486607412500000000) (739657312311349046477) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (739657312311349046477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739657312311349046476 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (85486607412500000000 : Int) * 8 < (1 : Int) * 739657312311349046477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55764453011349046476 rfl
  have hBridge13 : q11EdgeS002G036082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G036082P03AtanIndex]
theorem q11EdgeS002G036082P03AtanRatio_exact : (q11EdgeS002G036082P03AtanReduced - (q11EdgeS002G036082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082P03AtanReduced * ((q11EdgeS002G036082P03AtanIndex : Rat) / 4)) = q11EdgeS002G036082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G036082P03AtanReduced = N3.frac (85486607412500000000) (739657312311349046477) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G036082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G036082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G036082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (739657312311349046477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (739657312311349046477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((85486607412500000000 : Int) * 1 - (0 : Int) * 739657312311349046477) * (739657312311349046477 : Int) = (85486607412500000000 : Int) * 739657312311349046477 * 1 := rfl
  have hBridge16 : (q11EdgeS002G036082P03AtanReduced - ((q11EdgeS002G036082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (85486607412500000000) (739657312311349046477) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (739657312311349046477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85486607412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 739657312311349046477 * 1 := rfl
  have hBridge22 : (q11EdgeS002G036082P03AtanReduced * ((q11EdgeS002G036082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082P03AtanReduced * ((q11EdgeS002G036082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (739657312311349046477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (739657312311349046477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (85486607412500000000 : Int) * 1 * (739657312311349046477 : Int) = (85486607412500000000 : Int) * 739657312311349046477 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P03AtanReduced - ((q11EdgeS002G036082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P03AtanReduced * ((q11EdgeS002G036082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (85486607412500000000) (739657312311349046477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082P03AtanRatio = N3.frac (85486607412500000000) (739657312311349046477) := rfl
  have hInt35 : (739657312311349046477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (739657312311349046477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (85486607412500000000 : Int) * 739657312311349046477 = (85486607412500000000 : Int) * 739657312311349046477 := rfl
  have hBridge38 : ((q11EdgeS002G036082P03AtanReduced - ((q11EdgeS002G036082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P03AtanReduced * ((q11EdgeS002G036082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082P03AtanDown_exact : rdn q11EdgeS002G036082P03AtanRatio = q11EdgeS002G036082P03AtanDown := by
  have hBridge1 : q11EdgeS002G036082P03AtanRatio = N3.frac (85486607412500000000) (739657312311349046477) := rfl
  have hInt2 : 0 < (739657312311349046477 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (127077117071 : Int) * 739657312311349046477 ≤ (85486607412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155230108498050891133 rfl
  have hInt4 : (85486607412500000000 : Int) * 1099511627776 < ((127077117071 : Int)+1) * 739657312311349046477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584427203813298155343 rfl
  have hBridge5 : (rdn q11EdgeS002G036082P03AtanRatio) = N3.frac (127077117071) 1099511627776 := root129_rdn_cert (127077117071 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127077117071 : Int) * 1099511627776 = (127077117071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082P03AtanRatio) = q11EdgeS002G036082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082P03AtanUp_exact : rup q11EdgeS002G036082P03AtanRatio = q11EdgeS002G036082P03AtanUp := by
  have hBridge1 : q11EdgeS002G036082P03AtanRatio = N3.frac (85486607412500000000) (739657312311349046477) := rfl
  have hInt2 : 0 < (739657312311349046477 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((127077117072 : Int)-1) * 739657312311349046477 < (85486607412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155230108498050891132 rfl
  have hInt4 : (85486607412500000000 : Int) * 1099511627776 ≤ (127077117072 : Int) * 739657312311349046477 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584427203813298155344 rfl
  have hBridge5 : (rup q11EdgeS002G036082P03AtanRatio) = N3.frac (127077117072) 1099511627776 := root129_rup_cert (127077117072 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P03AtanUp = N3.frac (7942319817) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127077117072 : Int) * 68719476736 = (7942319817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082P03AtanRatio) = q11EdgeS002G036082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082P03AtanH0 : Rat := ((8907972483600154267327159649454671648578193729227818265999627514440678849107324676750770844562044591923929487954686948393893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G036082P03AtanH1 : Rat := ((2447479003227603963251074855755023694805907878823515565218397064333053319294101200515991959805070267 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G036082P03AtanH2 : Rat := ((1212862472450024588146516908587102109456837707914447409721781023370452056293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G036082P03AtanH3 : Rat := ((143201862258916525540781158022354557984907994528895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G036082P03AtanH4 : Rat := ((13152846672613231165196567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G036082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P03AtanP1 : Rat := ((16148593683076639619041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G036082P03AtanP2 : Rat := ((260777077941102748624831911867212749609759681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G036082P03AtanP3 : Rat := ((4211183073530876348404928828205729647523388771853285226367401685921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G036082P03AtanP4 : Rat := ((68004684379499977771773254655320268943802418171662721733926020545680521750553006573221761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G036082P03AtanP5 : Rat := ((1098180016590413968847746317601751907687565237262735718565715348908533967657022477830042903497584647635051151201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G036082P03AtanP6 : Rat := ((17734062878792958313799603359515138685729023987070780235165427546856832390161115934510280797089342403025908323524747005109593129618241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G036082P03AtanH6_exact : hsum (-q11EdgeS002G036082P03AtanDown ^ 2) 6 0 = q11EdgeS002G036082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge8 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (-16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082P03AtanH5_exact : hsum (-q11EdgeS002G036082P03AtanDown ^ 2) 5 1 = q11EdgeS002G036082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge8 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (-16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16148593683076639619041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH6)) = q11EdgeS002G036082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P03AtanDown ^ 2) 5 0 q11EdgeS002G036082P03AtanH6 q11EdgeS002G036082P03AtanH5 q11EdgeS002G036082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a0e22b722ccadfc8 : q11EdgeS002G036082P03AtanH4 = N3.frac (13152846672613231165196567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanH4_exact : hsum (-q11EdgeS002G036082P03AtanDown ^ 2) 4 2 = q11EdgeS002G036082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge8 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (-16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P03AtanH4 = N3.frac (13152846672613231165196567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a0e22b722ccadfc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16148593683076639619041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16148593683076639619041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH5) = N3.frac (-16148593683076639619041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16148593683076639619041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13152846672613231165196567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH5)) = N3.frac (13152846672613231165196567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13152846672613231165196567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13152846672613231165196567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH5)) = q11EdgeS002G036082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P03AtanDown ^ 2) 4 1 q11EdgeS002G036082P03AtanH5 q11EdgeS002G036082P03AtanH4 q11EdgeS002G036082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2634d1743fdabb5b : q11EdgeS002G036082P03AtanH3 = N3.frac (143201862258916525540781158022354557984907994528895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanH3_exact : hsum (-q11EdgeS002G036082P03AtanDown ^ 2) 3 3 = q11EdgeS002G036082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge8 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (-16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P03AtanH3 = N3.frac (143201862258916525540781158022354557984907994528895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2634d1743fdabb5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P03AtanH4 = N3.frac (13152846672613231165196567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a0e22b722ccadfc8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16148593683076639619041 : Int) * (13152846672613231165196567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-212399976691837623054805773793922994432761032247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH4) = N3.frac (-212399976691837623054805773793922994432761032247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-212399976691837623054805773793922994432761032247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143201862258916525540781158022354557984907994528895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH4)) = N3.frac (143201862258916525540781158022354557984907994528895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143201862258916525540781158022354557984907994528895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143201862258916525540781158022354557984907994528895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH4)) = q11EdgeS002G036082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P03AtanDown ^ 2) 3 2 q11EdgeS002G036082P03AtanH4 q11EdgeS002G036082P03AtanH3 q11EdgeS002G036082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_940213085202a61b : q11EdgeS002G036082P03AtanH2 = N3.frac (1212862472450024588146516908587102109456837707914447409721781023370452056293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanH2_exact : hsum (-q11EdgeS002G036082P03AtanDown ^ 2) 2 4 = q11EdgeS002G036082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge8 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (-16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P03AtanH2 = N3.frac (1212862472450024588146516908587102109456837707914447409721781023370452056293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_940213085202a61b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P03AtanH3 = N3.frac (143201862258916525540781158022354557984907994528895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2634d1743fdabb5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16148593683076639619041 : Int) * (143201862258916525540781158022354557984907994528895 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2312508688279150450941651885548084402321726524071305651298414825066689695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH3) = N3.frac (-2312508688279150450941651885548084402321726524071305651298414825066689695) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2312508688279150450941651885548084402321726524071305651298414825066689695 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212862472450024588146516908587102109456837707914447409721781023370452056293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH3)) = N3.frac (1212862472450024588146516908587102109456837707914447409721781023370452056293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212862472450024588146516908587102109456837707914447409721781023370452056293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212862472450024588146516908587102109456837707914447409721781023370452056293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH3)) = q11EdgeS002G036082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P03AtanDown ^ 2) 2 3 q11EdgeS002G036082P03AtanH3 q11EdgeS002G036082P03AtanH2 q11EdgeS002G036082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d0b652e709998979 : q11EdgeS002G036082P03AtanH1 = N3.frac (2447479003227603963251074855755023694805907878823515565218397064333053319294101200515991959805070267) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanH1_exact : hsum (-q11EdgeS002G036082P03AtanDown ^ 2) 1 5 = q11EdgeS002G036082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge8 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (-16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P03AtanH1 = N3.frac (2447479003227603963251074855755023694805907878823515565218397064333053319294101200515991959805070267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0b652e709998979
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P03AtanH2 = N3.frac (1212862472450024588146516908587102109456837707914447409721781023370452056293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_940213085202a61b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16148593683076639619041 : Int) * (1212862472450024588146516908587102109456837707914447409721781023370452056293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19586023261047181915175214870808997560215844498418384070435992701610463982538634760529250606675013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH2) = N3.frac (-19586023261047181915175214870808997560215844498418384070435992701610463982538634760529250606675013) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19586023261047181915175214870808997560215844498418384070435992701610463982538634760529250606675013 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447479003227603963251074855755023694805907878823515565218397064333053319294101200515991959805070267 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH2)) = N3.frac (2447479003227603963251074855755023694805907878823515565218397064333053319294101200515991959805070267) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447479003227603963251074855755023694805907878823515565218397064333053319294101200515991959805070267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447479003227603963251074855755023694805907878823515565218397064333053319294101200515991959805070267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH2)) = q11EdgeS002G036082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P03AtanDown ^ 2) 1 4 q11EdgeS002G036082P03AtanH2 q11EdgeS002G036082P03AtanH1 q11EdgeS002G036082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_629ad2b67f5979ea : q11EdgeS002G036082P03AtanH0 = N3.frac (8907972483600154267327159649454671648578193729227818265999627514440678849107324676750770844562044591923929487954686948393893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanH0_exact : hsum (-q11EdgeS002G036082P03AtanDown ^ 2) 0 6 = q11EdgeS002G036082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge8 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (-16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P03AtanH0 = N3.frac (8907972483600154267327159649454671648578193729227818265999627514440678849107324676750770844562044591923929487954686948393893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_629ad2b67f5979ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P03AtanH1 = N3.frac (2447479003227603963251074855755023694805907878823515565218397064333053319294101200515991959805070267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0b652e709998979
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16148593683076639619041 : Int) * (2447479003227603963251074855755023694805907878823515565218397064333053319294101200515991959805070267 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-39523343970983995830600281535764495974236842925441205958607155972665161181030062640950304553632994001475002930883116153947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH1) = N3.frac (-39523343970983995830600281535764495974236842925441205958607155972665161181030062640950304553632994001475002930883116153947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-39523343970983995830600281535764495974236842925441205958607155972665161181030062640950304553632994001475002930883116153947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8907972483600154267327159649454671648578193729227818265999627514440678849107324676750770844562044591923929487954686948393893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH1)) = N3.frac (8907972483600154267327159649454671648578193729227818265999627514440678849107324676750770844562044591923929487954686948393893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8907972483600154267327159649454671648578193729227818265999627514440678849107324676750770844562044591923929487954686948393893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8907972483600154267327159649454671648578193729227818265999627514440678849107324676750770844562044591923929487954686948393893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P03AtanDown ^ 2)) * q11EdgeS002G036082P03AtanH1)) = q11EdgeS002G036082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P03AtanDown ^ 2) 0 5 q11EdgeS002G036082P03AtanH1 q11EdgeS002G036082P03AtanH0 q11EdgeS002G036082P03AtanH1_exact hBridge33
theorem q11EdgeS002G036082P03AtanP0_exact : (q11EdgeS002G036082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G036082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8b0aef2df537deba : q11EdgeS002G036082P03AtanP1 = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanP1_exact : (q11EdgeS002G036082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G036082P03AtanP1 = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b0aef2df537deba
  have hBridge2 : q11EdgeS002G036082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge10 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16148593683076639619041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P03AtanP0 * (q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16148593683076639619041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16148593683076639619041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P03AtanP0 * (q11EdgeS002G036082P03AtanDown ^ 2)) = q11EdgeS002G036082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P03AtanDown ^ 2) 0 q11EdgeS002G036082P03AtanP0 q11EdgeS002G036082P03AtanP1 q11EdgeS002G036082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_637da7e0a38ad5d3 : q11EdgeS002G036082P03AtanP2 = N3.frac (260777077941102748624831911867212749609759681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanP2_exact : (q11EdgeS002G036082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G036082P03AtanP2 = N3.frac (260777077941102748624831911867212749609759681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_637da7e0a38ad5d3
  have hBridge2 : q11EdgeS002G036082P03AtanP1 = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b0aef2df537deba
  have hBridge3 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge10 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16148593683076639619041 : Int) * (16148593683076639619041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (260777077941102748624831911867212749609759681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P03AtanP1 * (q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (260777077941102748624831911867212749609759681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260777077941102748624831911867212749609759681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (260777077941102748624831911867212749609759681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P03AtanP1 * (q11EdgeS002G036082P03AtanDown ^ 2)) = q11EdgeS002G036082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P03AtanDown ^ 2) 1 q11EdgeS002G036082P03AtanP1 q11EdgeS002G036082P03AtanP2 q11EdgeS002G036082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9de4dc9d709a262e : q11EdgeS002G036082P03AtanP3 = N3.frac (4211183073530876348404928828205729647523388771853285226367401685921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanP3_exact : (q11EdgeS002G036082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G036082P03AtanP3 = N3.frac (4211183073530876348404928828205729647523388771853285226367401685921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9de4dc9d709a262e
  have hBridge2 : q11EdgeS002G036082P03AtanP2 = N3.frac (260777077941102748624831911867212749609759681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_637da7e0a38ad5d3
  have hBridge3 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge10 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260777077941102748624831911867212749609759681 : Int) * (16148593683076639619041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4211183073530876348404928828205729647523388771853285226367401685921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P03AtanP2 * (q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (4211183073530876348404928828205729647523388771853285226367401685921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4211183073530876348404928828205729647523388771853285226367401685921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4211183073530876348404928828205729647523388771853285226367401685921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P03AtanP2 * (q11EdgeS002G036082P03AtanDown ^ 2)) = q11EdgeS002G036082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P03AtanDown ^ 2) 2 q11EdgeS002G036082P03AtanP2 q11EdgeS002G036082P03AtanP3 q11EdgeS002G036082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_41a44f1034237d5a : q11EdgeS002G036082P03AtanP4 = N3.frac (68004684379499977771773254655320268943802418171662721733926020545680521750553006573221761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanP4_exact : (q11EdgeS002G036082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G036082P03AtanP4 = N3.frac (68004684379499977771773254655320268943802418171662721733926020545680521750553006573221761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_41a44f1034237d5a
  have hBridge2 : q11EdgeS002G036082P03AtanP3 = N3.frac (4211183073530876348404928828205729647523388771853285226367401685921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9de4dc9d709a262e
  have hBridge3 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge10 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4211183073530876348404928828205729647523388771853285226367401685921 : Int) * (16148593683076639619041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (68004684379499977771773254655320268943802418171662721733926020545680521750553006573221761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P03AtanP3 * (q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (68004684379499977771773254655320268943802418171662721733926020545680521750553006573221761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68004684379499977771773254655320268943802418171662721733926020545680521750553006573221761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (68004684379499977771773254655320268943802418171662721733926020545680521750553006573221761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P03AtanP3 * (q11EdgeS002G036082P03AtanDown ^ 2)) = q11EdgeS002G036082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P03AtanDown ^ 2) 3 q11EdgeS002G036082P03AtanP3 q11EdgeS002G036082P03AtanP4 q11EdgeS002G036082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3b3981c4a351391c : q11EdgeS002G036082P03AtanP5 = N3.frac (1098180016590413968847746317601751907687565237262735718565715348908533967657022477830042903497584647635051151201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanP5_exact : (q11EdgeS002G036082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G036082P03AtanP5 = N3.frac (1098180016590413968847746317601751907687565237262735718565715348908533967657022477830042903497584647635051151201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b3981c4a351391c
  have hBridge2 : q11EdgeS002G036082P03AtanP4 = N3.frac (68004684379499977771773254655320268943802418171662721733926020545680521750553006573221761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_41a44f1034237d5a
  have hBridge3 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge10 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68004684379499977771773254655320268943802418171662721733926020545680521750553006573221761 : Int) * (16148593683076639619041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1098180016590413968847746317601751907687565237262735718565715348908533967657022477830042903497584647635051151201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P03AtanP4 * (q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (1098180016590413968847746317601751907687565237262735718565715348908533967657022477830042903497584647635051151201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1098180016590413968847746317601751907687565237262735718565715348908533967657022477830042903497584647635051151201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1098180016590413968847746317601751907687565237262735718565715348908533967657022477830042903497584647635051151201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P03AtanP4 * (q11EdgeS002G036082P03AtanDown ^ 2)) = q11EdgeS002G036082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P03AtanDown ^ 2) 4 q11EdgeS002G036082P03AtanP4 q11EdgeS002G036082P03AtanP5 q11EdgeS002G036082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a080ce5d07243ee : q11EdgeS002G036082P03AtanP6 = N3.frac (17734062878792958313799603359515138685729023987070780235165427546856832390161115934510280797089342403025908323524747005109593129618241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanP6_exact : (q11EdgeS002G036082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G036082P03AtanP6 = N3.frac (17734062878792958313799603359515138685729023987070780235165427546856832390161115934510280797089342403025908323524747005109593129618241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a080ce5d07243ee
  have hBridge2 : q11EdgeS002G036082P03AtanP5 = N3.frac (1098180016590413968847746317601751907687565237262735718565715348908533967657022477830042903497584647635051151201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b3981c4a351391c
  have hBridge3 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127077117071 : Int) * (127077117071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16148593683076639619041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P03AtanDown ^ 2) = (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanDown) := pow_two q11EdgeS002G036082P03AtanDown
  have hBridge10 : (q11EdgeS002G036082P03AtanDown ^ 2) = N3.frac (16148593683076639619041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1098180016590413968847746317601751907687565237262735718565715348908533967657022477830042903497584647635051151201 : Int) * (16148593683076639619041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17734062878792958313799603359515138685729023987070780235165427546856832390161115934510280797089342403025908323524747005109593129618241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P03AtanP5 * (q11EdgeS002G036082P03AtanDown ^ 2)) = N3.frac (17734062878792958313799603359515138685729023987070780235165427546856832390161115934510280797089342403025908323524747005109593129618241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17734062878792958313799603359515138685729023987070780235165427546856832390161115934510280797089342403025908323524747005109593129618241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17734062878792958313799603359515138685729023987070780235165427546856832390161115934510280797089342403025908323524747005109593129618241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P03AtanP5 * (q11EdgeS002G036082P03AtanDown ^ 2)) = q11EdgeS002G036082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P03AtanDown ^ 2) 5 q11EdgeS002G036082P03AtanP5 q11EdgeS002G036082P03AtanP6 q11EdgeS002G036082P03AtanP5_exact hBridge19
def q11EdgeS002G036082P03AtanSeries : QI := ⟨((17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449 : Rat) / (45045 * 2 ^ 520)), ((17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G036082P03AtanShifted : QI := ⟨((17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449 : Rat) / (45045 * 2 ^ 520)), ((17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G036082P03AtanPositive : QI := ⟨((4292946899674969537897069841398690891509462983869891818979998558632497814028331649695016995811859923627873514758795859679816986681948480529804644650836644671771801603899905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4292946899677949513936255829510729644236104052105867120563199732492835437532920827511117554573921019296264686136164993609151626971089925560232776229180264778630884641484843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G036082P03AtanValue : QI := ⟨((800296520379 : Rat) / 549755813888), ((200074130095 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_4e142c61229433bd : q11EdgeS002G036082P03AtanSeries.lo = N3.frac (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48489bad1809a9e4 : q11EdgeS002G036082P03AtanSeries.hi = N3.frac (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanSeries_exact : atser q11EdgeS002G036082P03AtanRatio = q11EdgeS002G036082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082P03AtanRatio q11EdgeS002G036082P03AtanDown q11EdgeS002G036082P03AtanUp q11EdgeS002G036082P03AtanH0 q11EdgeS002G036082P03AtanP6 q11EdgeS002G036082P03AtanSeries
    q11EdgeS002G036082P03AtanDown_exact q11EdgeS002G036082P03AtanUp_exact q11EdgeS002G036082P03AtanH0_exact q11EdgeS002G036082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P03AtanDown = N3.frac (127077117071) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082P03AtanUp = N3.frac (7942319817) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G036082P03AtanH0 = N3.frac (8907972483600154267327159649454671648578193729227818265999627514440678849107324676750770844562044591923929487954686948393893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_629ad2b67f5979ea
  have hBridge7 : q11EdgeS002G036082P03AtanP6 = N3.frac (17734062878792958313799603359515138685729023987070780235165427546856832390161115934510280797089342403025908323524747005109593129618241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a080ce5d07243ee
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (127077117071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127077117071 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G036082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (127077117071 : Int) * (8907972483600154267327159649454671648578193729227818265999627514440678849107324676750770844562044591923929487954686948393893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1131999462163703431382793697031658630394235695226801536218346884494970889192725041791064938503904484331039608667166837684206476182447403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanH0) = N3.frac (1131999462163703431382793697031658630394235695226801536218346884494970889192725041791064938503904484331039608667166837684206476182447403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (127077117071 : Int) * (17734062878792958313799603359515138685729023987070780235165427546856832390161115934510280797089342403025908323524747005109593129618241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2253593584592848046813134950950470180563188258187560730307429947423694027720728878161766521904805560595727816674667618533968401317674489094092111 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanP6) = N3.frac (2253593584592848046813134950950470180563188258187560730307429947423694027720728878161766521904805560595727816674667618533968401317674489094092111) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2253593584592848046813134950950470180563188258187560730307429947423694027720728878161766521904805560595727816674667618533968401317674489094092111 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2253593584592848046813134950950470180563188258187560730307429947423694027720728878161766521904805560595727816674667618533968401317674489094092111 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanP6) / (13 : Rat)) = N3.frac (2253593584592848046813134950950470180563188258187560730307429947423694027720728878161766521904805560595727816674667618533968401317674489094092111) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1131999462163703431382793697031658630394235695226801536218346884494970889192725041791064938503904484331039608667166837684206476182447403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2253593584592848046813134950950470180563188258187560730307429947423694027720728878161766521904805560595727816674667618533968401317674489094092111 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanH0) - ((q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanP6) / (13 : Rat))) = N3.frac (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1131999462163703431382793697031658630394235695226801536218346884494970889192725041791064938503904484331039608667166837684206476182447403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2253593584592848046813134950950470180563188258187560730307429947423694027720728878161766521904805560595727816674667618533968401317674489094092111 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17790543908802278216486476348539611463745003358054608421362500353408709933288857935351972489774410042411386468548397291149452505620174466670497153781075319556679 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanH0) + ((q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanP6) / (13 : Rat))) = N3.frac (17790543908802278216486476348539611463745003358054608421362500353408709933288857935351972489774410042411386468548397291149452505620174466670497153781075319556679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7942319817 : Int) * 1099511627776 - (127077117071 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G036082P03AtanUp - q11EdgeS002G036082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17790543908802278216486476348539611463745003358054608421362500353408709933288857935351972489774410042411386468548397291149452505620174466670497153781075319556679 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanH0) + ((q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P03AtanUp - q11EdgeS002G036082P03AtanDown)) = N3.frac (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G036082P03AtanSeries.lo = N3.frac (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e142c61229433bd
  have hBridge52 : q11EdgeS002G036082P03AtanSeries.hi = N3.frac (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48489bad1809a9e4
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanH0) - ((q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanP6) / (13 : Rat))) = q11EdgeS002G036082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanH0) + ((q11EdgeS002G036082P03AtanDown * q11EdgeS002G036082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P03AtanUp - q11EdgeS002G036082P03AtanDown)) = q11EdgeS002G036082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d706b7ea92e47b66 : q11EdgeS002G036082P03AtanShifted.lo = N3.frac (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45da308a35537f7a : q11EdgeS002G036082P03AtanShifted.hi = N3.frac (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanShifted_exact : atanS q11EdgeS002G036082P03AtanReduced = q11EdgeS002G036082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082P03AtanReduced q11EdgeS002G036082P03AtanRatio q11EdgeS002G036082P03AtanIndex q11EdgeS002G036082P03AtanSeries q11EdgeS002G036082P03AtanShifted
    q11EdgeS002G036082P03AtanIndex_exact q11EdgeS002G036082P03AtanRatio_exact q11EdgeS002G036082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P03AtanSeries.lo = N3.frac (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e142c61229433bd
  have hBridge5 : q11EdgeS002G036082P03AtanSeries.hi = N3.frac (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48489bad1809a9e4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G036082P03AtanSeries.lo) = N3.frac (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G036082P03AtanSeries.hi) = N3.frac (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G036082P03AtanShifted.lo = N3.frac (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d706b7ea92e47b66
  have hBridge17 : q11EdgeS002G036082P03AtanShifted.hi = N3.frac (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45da308a35537f7a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G036082P03AtanSeries.lo) = q11EdgeS002G036082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G036082P03AtanSeries.hi) = q11EdgeS002G036082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G036082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff5826aa729a4464 : q11EdgeS002G036082P03AtanPositive.lo = N3.frac (4292946899674969537897069841398690891509462983869891818979998558632497814028331649695016995811859923627873514758795859679816986681948480529804644650836644671771801603899905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47ef58bc4505ea56 : q11EdgeS002G036082P03AtanPositive.hi = N3.frac (4292946899677949513936255829510729644236104052105867120563199732492835437532920827511117554573921019296264686136164993609151626971089925560232776229180264778630884641484843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P03AtanPositive_exact : atanP q11EdgeS002G036082P03AtanMagnitude = q11EdgeS002G036082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082P03AtanMagnitude q11EdgeS002G036082P03AtanReduced q11EdgeS002G036082P03AtanShifted q11EdgeS002G036082P03AtanPositive
    q11EdgeS002G036082P03AtanReduced_exact q11EdgeS002G036082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P03AtanMagnitude = N3.frac (739657312311349046477) (85486607412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (85486607412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85486607412499999999 rfl
  have hInt7 : (1 : Int) * 85486607412500000000 < (739657312311349046477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654170704898849046476 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082P03AtanShifted.lo = N3.frac (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d706b7ea92e47b66
  have hBridge24 : q11EdgeS002G036082P03AtanShifted.hi = N3.frac (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45da308a35537f7a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17790543908942897379935460218602195510961036534297054024698843978899160658535182805327108832132729230823881464389291695261816266948499920734970694592697160534599 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4292946899674969537897069841398690891509462983869891818979998558632497814028331649695016995811859923627873514758795859679816986681948480529804644650836644671771801603899905557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P03AtanShifted.hi) = N3.frac (4292946899674969537897069841398690891509462983869891818979998558632497814028331649695016995811859923627873514758795859679816986681948480529804644650836644671771801603899905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17790543908786660812945247911575196438534916599703305526733260557547679443753211735739867838648749000414586166013468897379897059023734065649365669571653261227449 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4292946899677949513936255829510729644236104052105867120563199732492835437532920827511117554573921019296264686136164993609151626971089925560232776229180264778630884641484843499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P03AtanShifted.lo) = N3.frac (4292946899677949513936255829510729644236104052105867120563199732492835437532920827511117554573921019296264686136164993609151626971089925560232776229180264778630884641484843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082P03AtanPositive.lo = N3.frac (4292946899674969537897069841398690891509462983869891818979998558632497814028331649695016995811859923627873514758795859679816986681948480529804644650836644671771801603899905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff5826aa729a4464
  have hBridge46 : q11EdgeS002G036082P03AtanPositive.hi = N3.frac (4292946899677949513936255829510729644236104052105867120563199732492835437532920827511117554573921019296264686136164993609151626971089925560232776229180264778630884641484843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47ef58bc4505ea56
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4292946899674969537897069841398690891509462983869891818979998558632497814028331649695016995811859923627873514758795859679816986681948480529804644650836644671771801603899905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4292946899674969537897069841398690891509462983869891818979998558632497814028331649695016995811859923627873514758795859679816986681948480529804644650836644671771801603899905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P03AtanShifted.hi) = q11EdgeS002G036082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4292946899677949513936255829510729644236104052105867120563199732492835437532920827511117554573921019296264686136164993609151626971089925560232776229180264778630884641484843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4292946899677949513936255829510729644236104052105867120563199732492835437532920827511117554573921019296264686136164993609151626971089925560232776229180264778630884641484843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P03AtanShifted.lo) = q11EdgeS002G036082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082P03AtanValue_exact : atanI q11EdgeS002G036082P03AtanArgument = q11EdgeS002G036082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082P03AtanArgument q11EdgeS002G036082P03AtanMagnitude q11EdgeS002G036082P03AtanPositive q11EdgeS002G036082P03AtanValue
    q11EdgeS002G036082P03AtanMagnitude_exact q11EdgeS002G036082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P03AtanArgument = N3.frac (739657312311349046477) (85486607412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (85486607412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85486607412499999999 rfl
  have hInt7 : (0 : Int) * 85486607412500000000 ≤ (739657312311349046477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739657312311349046477 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P03AtanPositive.lo = N3.frac (4292946899674969537897069841398690891509462983869891818979998558632497814028331649695016995811859923627873514758795859679816986681948480529804644650836644671771801603899905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff5826aa729a4464
  have hBridge10 : q11EdgeS002G036082P03AtanPositive.hi = N3.frac (4292946899677949513936255829510729644236104052105867120563199732492835437532920827511117554573921019296264686136164993609151626971089925560232776229180264778630884641484843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47ef58bc4505ea56
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1600593040758 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4292946899674969537897069841398690891509462983869891818979998558632497814028331649695016995811859923627873514758795859679816986681948480529804644650836644671771801603899905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 497853812844399779295242124345213309506150446830725719129675672975107940027056593080310708889294963813829217523201244791531171053998692418362028411415312320112748749737951232 rfl
  have hInt13 : (4292946899674969537897069841398690891509462983869891818979998558632497814028331649695016995811859923627873514758795859679816986681948480529804644650836644671771801603899905557 : Int) * 1099511627776 < ((1600593040758 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2451143785809234431399640473526770766725822372449471349715821520542698997153914713414027317287112091363404596207317623180672655368189458183381642093853526079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G036082P03AtanPositive.lo) = N3.frac (1600593040758) 1099511627776 := root129_rdn_cert (1600593040758 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1600593040760 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4292946899677949513936255829510729644236104052105867120563199732492835437532920827511117554573921019296264686136164993609151626971089925560232776229180264778630884641484843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 825374519769628519679073598935108530302870354228561218337980583923585709580319431962907453827727460875111818854763677756668867542671343703520171463339927225878453218101428223 rfl
  have hInt17 : (4292946899677949513936255829510729644236104052105867120563199732492835437532920827511117554573921019296264686136164993609151626971089925560232776229180264778630884641484843499 : Int) * 1099511627776 ≤ (1600593040760 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2123623078884005691015808998936875545929102465051635850507516609594221227600651874531430572348679594302121994875755190215534958879516806898223499041928911174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G036082P03AtanPositive.hi) = N3.frac (1600593040760) 1099511627776 := root129_rup_cert (1600593040760 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082P03AtanValue.lo = N3.frac (800296520379) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G036082P03AtanValue.hi = N3.frac (200074130095) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1600593040758 : Int) * 549755813888 = (800296520379 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082P03AtanPositive.lo) = q11EdgeS002G036082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1600593040760 : Int) * 137438953472 = (200074130095 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082P03AtanPositive.hi) = q11EdgeS002G036082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082P03 : EV := ⟨⟨((-501908984965 : Rat) / 1099511627776), ((-501908984957 : Rat) / 1099511627776)⟩, ⟨((1259029391611 : Rat) / 2199023255552), ((629514695809 : Rat) / 1099511627776)⟩, ⟨((800296520379 : Rat) / 549755813888), ((200074130095 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G036082P03AtU_exact : edge q11EdgeS002G036082P03U q11EdgeS002G036082Y = q11EdgeS002G036082P03 := by
  refine q11Edge082_exact q11EdgeS002G036082P03U q11EdgeS002G036082Y q11EdgeS002G036082P03LogArgument q11EdgeS002G036082P03AtanArgument q11EdgeS002G036082P03LogValue q11EdgeS002G036082P03AtanValue q11EdgeS002G036082P03
    q11EdgeS002G036082P03LogArgument_exact q11EdgeS002G036082P03AtanArgument_exact q11EdgeS002G036082P03LogValue_exact q11EdgeS002G036082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P03U = N3.frac (2218971936934047139431) (1260033621086110501250) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (1260033621086110501250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260033621086110501249 rfl
  have hInt18 : (0 : Int) * 1260033621086110501250 ≤ (2218971936934047139431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218971936934047139431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082P03LogValue.lo = N3.frac (1259029391611) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G036082P03LogValue.hi = N3.frac (629514695809) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1259029391611 : Int) * (2199023255552 : Int) = (1259029391611 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.lo) = N3.frac (1259029391611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (629514695809 : Int) * (1099511627776 : Int) = (629514695809 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.hi) = N3.frac (629514695809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082P03AtanValue.lo = N3.frac (800296520379) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G036082P03AtanValue.hi = N3.frac (200074130095) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1259029391611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-939993863941 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.lo) - (1 : Rat)) = N3.frac (-939993863941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260033621086110501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2770843235545753908587989565440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2218971936934047139431 : Int) * (-939993863941 : Int) * (2770843235545753908587989565440000 : Int) = (-2085820004975279939472783670157571 : Int) * 1260033621086110501250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2085820004975279939472783670157571) (2770843235545753908587989565440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (800296520379 : Int) * (4329442555540240482168733696 : Int) = (1282774395960550850800078125 : Int) * 1008026896868888401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082P03AtanValue.lo) = N3.frac (1282774395960550850800078125) (4329442555540240482168733696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2770843235545753908587989565440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2770843235545753908587989565440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2085820004975279939472783670157571 : Int) * 4329442555540240482168733696 + (1282774395960550850800078125 : Int) * 2770843235545753908587989565440000) * (2770843235545753908587989565440000 : Int) = (-1264844391560527394960733670157571 : Int) * 2770843235545753908587989565440000 * 4329442555540240482168733696 := rfl
  have hBridge57 : ((q11EdgeS002G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P03AtanValue.lo)) = N3.frac (-1264844391560527394960733670157571) (2770843235545753908587989565440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((629514695809 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-469996931967 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.hi) - (1 : Rat)) = N3.frac (-469996931967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260033621086110501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1385421617772876954293994782720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2218971936934047139431 : Int) * (-469996931967 : Int) * (1385421617772876954293994782720000 : Int) = (-1042910002479873567957122670090777 : Int) * 1260033621086110501250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1042910002479873567957122670090777) (1385421617772876954293994782720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1082360638885060120542183424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (200074130095 : Int) * (1082360638885060120542183424 : Int) = (320693598990538431172265625 : Int) * 1008026896868888401 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082P03AtanValue.hi) = N3.frac (320693598990538431172265625) (1082360638885060120542183424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1385421617772876954293994782720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082360638885060120542183424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1385421617772876954293994782720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1042910002479873567957122670090777 : Int) * 1082360638885060120542183424 + (320693598990538431172265625 : Int) * 1385421617772876954293994782720000) * (1385421617772876954293994782720000 : Int) = (-632422195771984376056622670090777 : Int) * 1385421617772876954293994782720000 * 1082360638885060120542183424 := rfl
  have hBridge77 : ((q11EdgeS002G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P03AtanValue.hi)) = N3.frac (-632422195771984376056622670090777) (1385421617772876954293994782720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2770843235545753908587989565440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-501908984965 : Int) * 2770843235545753908587989565440000 ≤ (-1264844391560527394960733670157571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1845959212762101901840278989307904 rfl
  have hInt80 : (-1264844391560527394960733670157571 : Int) * 1099511627776 < ((-501908984965 : Int)+1) * 2770843235545753908587989565440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924884022783652006747710576132095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P03AtanValue.lo))) = N3.frac (-501908984965) 1099511627776 := root129_rdn_cert (-501908984965 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1385421617772876954293994782720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-501908984957 : Int)-1) * 1385421617772876954293994782720000 < (-632422195771984376056622670090777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328238457472568973409309371138047 rfl
  have hInt84 : (-632422195771984376056622670090777 : Int) * 1099511627776 ≤ (-501908984957 : Int) * 1385421617772876954293994782720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1057183160300307980884685411581952 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P03AtanValue.hi))) = N3.frac (-501908984957) 1099511627776 := root129_rup_cert (-501908984957 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082P03.g.lo = N3.frac (-501908984965) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-501908984965 : Int) * 1099511627776 = (-501908984965 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P03AtanValue.lo))) = q11EdgeS002G036082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082P03.g.hi = N3.frac (-501908984957) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-501908984957 : Int) * 1099511627776 = (-501908984957 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P03AtanValue.hi))) = q11EdgeS002G036082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082P03.l.lo = N3.frac (1259029391611) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1259029391611 : Int) * 2199023255552 = (1259029391611 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.lo) = q11EdgeS002G036082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082P03.l.hi = N3.frac (629514695809) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (629514695809 : Int) * 1099511627776 = (629514695809 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P03LogValue.hi) = q11EdgeS002G036082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082P03.a.lo = N3.frac (800296520379) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (800296520379 : Int) * 549755813888 = (800296520379 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G036082P03AtanValue.lo = q11EdgeS002G036082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082P03.a.hi = N3.frac (200074130095) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (200074130095 : Int) * 137438953472 = (200074130095 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G036082P03AtanValue.hi = q11EdgeS002G036082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082P03_exact : edge (q11EdgeS002G036082X - pinnedEdge 3) q11EdgeS002G036082Y = q11EdgeS002G036082P03 := by
  rw [q11EdgeS002G036082P03U_exact]
  exact q11EdgeS002G036082P03AtU_exact

end Li2Lean.P0.Q11Data
end
