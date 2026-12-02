/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G037.Coordinates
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
def q11EdgeS001G037082P04U : Rat := ((129157171555197625211 : Rat) / 78401692340371445000)
def q11EdgeS001G037082P04LogArgument : Rat := ((16794934518993586069938041701934022794521 : Rat) / 6146825361834258508822600571388025000000)
def q11EdgeS001G037082P04AtanArgument : Rat := ((129157171555197625211 : Rat) / 10647044418750000000)
theorem q11EdgeS001G037082P04U_exact : q11EdgeS001G037082X - pinnedEdge 4 = q11EdgeS001G037082P04U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 32 - (24 : Int) * 78401692340371445000) * (78401692340371445000 : Int) = (129157171555197625211 : Int) * 78401692340371445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G037082X - pinnedEdge 4) = N3.frac (129157171555197625211) (78401692340371445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082P04U = N3.frac (129157171555197625211) (78401692340371445000) := rfl
  have hInt9 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129157171555197625211 : Int) * 78401692340371445000 = (129157171555197625211 : Int) * 78401692340371445000 := rfl
  have hBridge12 : (q11EdgeS001G037082X - pinnedEdge 4) = q11EdgeS001G037082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082P04LogArgument_exact : q11EdgeS001G037082P04U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082P04LogArgument := by
  have hBridge1 : q11EdgeS001G037082P04U = N3.frac (129157171555197625211) (78401692340371445000) := rfl
  have hInt2 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129157171555197625211 : Int) * (129157171555197625211 : Int) * (6146825361834258508822600571388025000000 : Int) = (16681574964138750544586479201934022794521 : Int) * 78401692340371445000 * 78401692340371445000 := rfl
  have hBridge6 : (q11EdgeS001G037082P04U * q11EdgeS001G037082P04U) = N3.frac (16681574964138750544586479201934022794521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04U ^ 2) = (q11EdgeS001G037082P04U * q11EdgeS001G037082P04U) := pow_two q11EdgeS001G037082P04U
  have hBridge8 : (q11EdgeS001G037082P04U ^ 2) = N3.frac (16681574964138750544586479201934022794521) (6146825361834258508822600571388025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt10 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129408883750000 : Int) * (2129408883750000 : Int) * (245873014473370340352904022855521 : Int) = (4534382194193421014062500000000 : Int) * 15680338468074289 * 15680338468074289 := rfl
  have hBridge14 : (q11EdgeS001G037082Y * q11EdgeS001G037082Y) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G037082Y ^ 2) = (q11EdgeS001G037082Y * q11EdgeS001G037082Y) := pow_two q11EdgeS001G037082Y
  have hBridge16 : (q11EdgeS001G037082Y ^ 2) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := hBridge15.trans hBridge14
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((16681574964138750544586479201934022794521 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 6146825361834258508822600571388025000000) * (6146825361834258508822600571388025000000 : Int) = (16794934518993586069938041701934022794521 : Int) * 6146825361834258508822600571388025000000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082P04U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (16794934518993586069938041701934022794521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082P04LogArgument = N3.frac (16794934518993586069938041701934022794521) (6146825361834258508822600571388025000000) := rfl
  have hInt23 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16794934518993586069938041701934022794521 : Int) * 6146825361834258508822600571388025000000 = (16794934518993586069938041701934022794521 : Int) * 6146825361834258508822600571388025000000 := rfl
  have hBridge26 : ((q11EdgeS001G037082P04U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082P04AtanArgument_exact : q11EdgeS001G037082P04U / q11EdgeS001G037082Y = q11EdgeS001G037082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G037082P04U = N3.frac (129157171555197625211) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129157171555197625211 : Int) * 15680338468074289 * (10647044418750000000 : Int) = (129157171555197625211 : Int) * 78401692340371445000 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082P04U / q11EdgeS001G037082Y) = N3.frac (129157171555197625211) (10647044418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082P04AtanArgument = N3.frac (129157171555197625211) (10647044418750000000) := rfl
  have hInt10 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129157171555197625211 : Int) * 10647044418750000000 = (129157171555197625211 : Int) * 10647044418750000000 := rfl
  have hBridge13 : (q11EdgeS001G037082P04U / q11EdgeS001G037082Y) = q11EdgeS001G037082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082P04LogK : Int := 2
def q11EdgeS001G037082P04LogDown : Rat := ((93880909577 : Rat) / 137438953472)
def q11EdgeS001G037082P04LogUp : Rat := ((751047276617 : Rat) / 1099511627776)
def q11EdgeS001G037082P04LogY : Rat := ((-43558043895 : Rat) / 231319863049)
theorem q11EdgeS001G037082P04LogK_exact : logRed q11EdgeS001G037082P04LogArgument = q11EdgeS001G037082P04LogK := by
  have hBridge1 : q11EdgeS001G037082P04LogArgument = N3.frac (16794934518993586069938041701934022794521) (6146825361834258508822600571388025000000) := rfl
  have hInt2 : (6146825361834258508822600571388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2832912019493371715927811561240069212119 : Int) * 16794934518993586069938041701934022794521 + (7740348727145756896849313210878585534844 : Int) * 6146825361834258508822600571388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082P04LogArgument.num = (16794934518993586069938041701934022794521 : Int) ∧ q11EdgeS001G037082P04LogArgument.den = (6146825361834258508822600571388025000000 : Nat) := N3.canonical hInt2 (-2832912019493371715927811561240069212119) (7740348727145756896849313210878585534844) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16794934518993586069938041701934022794521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16794934518993586069938041701934022794521 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16794934518993586069938041701934022794521 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6146825361834258508822600571388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6146825361834258508822600571388025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6146825361834258508822600571388025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12293650723668517017645201142776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16794934518993586069938041701934022794521 : Int) * 1 * (12293650723668517017645201142776050000000 : Int) = (16794934518993586069938041701934022794521 : Int) * 6146825361834258508822600571388025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082P04LogArgument / pow2z (1 : Int)) = N3.frac (16794934518993586069938041701934022794521) (12293650723668517017645201142776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12293650723668517017645201142776050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12293650723668517017645201142776049999999 rfl
  have hInt41 : (4 : Int) * 12293650723668517017645201142776050000000 < (16794934518993586069938041701934022794521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1210200662306690139233320534697868383562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G037082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G037082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16794934518993586069938041701934022794521 : Int) - (Nat.log2 6146825361834258508822600571388025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G037082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G037082P04LogDown_exact : rdn (q11EdgeS001G037082P04LogArgument / pow2z q11EdgeS001G037082P04LogK) = q11EdgeS001G037082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G037082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P04LogArgument = N3.frac (16794934518993586069938041701934022794521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24587301447337034035290402285552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16794934518993586069938041701934022794521 : Int) * 1 * (24587301447337034035290402285552100000000 : Int) = (16794934518993586069938041701934022794521 : Int) * 6146825361834258508822600571388025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P04LogArgument / pow2z q11EdgeS001G037082P04LogK) = N3.frac (16794934518993586069938041701934022794521) (24587301447337034035290402285552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24587301447337034035290402285552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751047276616 : Int) * 24587301447337034035290402285552100000000 ≤ (16794934518993586069938041701934022794521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10854851377377339912280141179979484215296 rfl
  have hInt18 : (16794934518993586069938041701934022794521 : Int) * 1099511627776 < ((751047276616 : Int)+1) * 24587301447337034035290402285552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13732450069959694123010261105572615784703 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082P04LogArgument / pow2z q11EdgeS001G037082P04LogK)) = N3.frac (751047276616) 1099511627776 := root129_rdn_cert (751047276616 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P04LogDown = N3.frac (93880909577) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751047276616 : Int) * 137438953472 = (93880909577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082P04LogArgument / pow2z q11EdgeS001G037082P04LogK)) = q11EdgeS001G037082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P04LogUp_exact : rup (q11EdgeS001G037082P04LogArgument / pow2z q11EdgeS001G037082P04LogK) = q11EdgeS001G037082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G037082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P04LogArgument = N3.frac (16794934518993586069938041701934022794521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24587301447337034035290402285552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16794934518993586069938041701934022794521 : Int) * 1 * (24587301447337034035290402285552100000000 : Int) = (16794934518993586069938041701934022794521 : Int) * 6146825361834258508822600571388025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P04LogArgument / pow2z q11EdgeS001G037082P04LogK) = N3.frac (16794934518993586069938041701934022794521) (24587301447337034035290402285552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24587301447337034035290402285552100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751047276617 : Int)-1) * 24587301447337034035290402285552100000000 < (16794934518993586069938041701934022794521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10854851377377339912280141179979484215295 rfl
  have hInt18 : (16794934518993586069938041701934022794521 : Int) * 1099511627776 ≤ (751047276617 : Int) * 24587301447337034035290402285552100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13732450069959694123010261105572615784704 rfl
  have hBridge19 : (rup (q11EdgeS001G037082P04LogArgument / pow2z q11EdgeS001G037082P04LogK)) = N3.frac (751047276617) 1099511627776 := root129_rup_cert (751047276617 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P04LogUp = N3.frac (751047276617) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751047276617 : Int) * 1099511627776 = (751047276617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082P04LogArgument / pow2z q11EdgeS001G037082P04LogK)) = q11EdgeS001G037082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P04LogY_exact : logCoordinate q11EdgeS001G037082P04LogDown = q11EdgeS001G037082P04LogY := by
  have hBridge1 : q11EdgeS001G037082P04LogDown = N3.frac (93880909577) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((93880909577 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-43558043895 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082P04LogDown - (1 : Rat)) = N3.frac (-43558043895) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((93880909577 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (231319863049 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082P04LogDown + (1 : Rat)) = N3.frac (231319863049) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-43558043895 : Int) * 137438953472 * (231319863049 : Int) = (-43558043895 : Int) * 137438953472 * (231319863049 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082P04LogDown - (1 : Rat)) / (q11EdgeS001G037082P04LogDown + (1 : Rat))) = N3.frac (-43558043895) (231319863049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082P04LogDown = ((q11EdgeS001G037082P04LogDown - (1 : Rat)) / (q11EdgeS001G037082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082P04LogDown = N3.frac (-43558043895) (231319863049) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt23 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-43558043895 : Int) * 231319863049 = (-43558043895 : Int) * 231319863049 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082P04LogDown = q11EdgeS001G037082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082P04LogH0 : Rat := ((34184847689920568902569764155483740823217614163995816980544513019522750674665254365970635222976635485615963014761052 : Rat) / 33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077)
def q11EdgeS001G037082P04LogH1 : Rat := ((645018623699843713961713710798184632071756906018434756240263084171283277204557459239399571757 : Rat) / 1893718369638530611037358271717023892191576973708882250285983789636516170084382080160275153831)
def q11EdgeS001G037082P04LogH2 : Rat := ((12104169083356895418144000352252634950857202878787885390232885918752352 : Rat) / 58984552457397565875631284477429039529273051327006609779260508619542385)
def q11EdgeS001G037082P04LogH3 : Rat := ((32388981774489380494815678125885244109264399511 : Rat) / 220466410489343294466419326950580598676044685677)
def q11EdgeS001G037082P04LogH4 : Rat := ((605673398142717992279636 : Rat) / 5297379025059803442063699)
def q11EdgeS001G037082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P04LogP1 : Rat := ((1897303187958746771025 : Rat) / 53508879041008115576401)
def q11EdgeS001G037082P04LogP2 : Rat := ((3599759387038423578302578884300863779550625 : Rat) / 2863200136225237590472978272085462320468112801)
def q11EdgeS001G037082P04LogP3 : Rat := ((6829834960912425235359448810806756871548066453604414144270640625 : Rat) / 153206629759474197079561777863452050725384548901315869556520801609201)
def q11EdgeS001G037082P04LogP4 : Rat := ((12958267644571247042355152101509617056107050381960381998667919281850487077926937890625 : Rat) / 8197915020080219095399819358082354511651848371034122295610319435655914156209446234460065601)
def q11EdgeS001G037082P04LogP5 : Rat := ((24585762512467707524335169540479527440296552883389900884251582158812083853182587985819809175377443369140625 : Rat) / 438661243197936060498201740032096509622101495714627015619581822768751696135194918396198791398307631062368387482001)
def q11EdgeS001G037082P04LogP6 : Rat := ((46646645593301629142520903118877573327509281974271901856692865768577503497263148422394181157333165766557317029455246347900390625 : Rat) / 23472271402256604670883665597057665705351663173835200429545669855173913559696082717165450353907705594303101199958598045085658351127858401)
theorem q11EdgeS001G037082P04LogH6_exact : hsum (q11EdgeS001G037082P04LogY ^ 2) 6 0 = q11EdgeS001G037082P04LogH6 := by
  have hBridge1 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt2 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge6 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge8 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082P04LogH5_exact : hsum (q11EdgeS001G037082P04LogY ^ 2) 5 1 = q11EdgeS001G037082P04LogH5 := by
  have hBridge1 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt2 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge6 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge8 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1897303187958746771025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 53508879041008115576401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH6)) = q11EdgeS001G037082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P04LogY ^ 2) 5 0 q11EdgeS001G037082P04LogH6 q11EdgeS001G037082P04LogH5 q11EdgeS001G037082P04LogH6_exact hBridge32
theorem q11EdgeS001G037082P04LogH4_exact : hsum (q11EdgeS001G037082P04LogY ^ 2) 4 2 = q11EdgeS001G037082P04LogH4 := by
  have hBridge1 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt2 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge6 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge8 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P04LogH4 = N3.frac (605673398142717992279636) (5297379025059803442063699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (588597669451089271340411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1897303187958746771025 : Int) * (1 : Int) * (588597669451089271340411 : Int) = (1897303187958746771025 : Int) * 53508879041008115576401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH5) = N3.frac (1897303187958746771025) (588597669451089271340411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (588597669451089271340411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5297379025059803442063699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 588597669451089271340411 + (1897303187958746771025 : Int) * 9) * (5297379025059803442063699 : Int) = (605673398142717992279636 : Int) * 9 * 588597669451089271340411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH5)) = N3.frac (605673398142717992279636) (5297379025059803442063699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5297379025059803442063699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5297379025059803442063699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (605673398142717992279636 : Int) * 5297379025059803442063699 = (605673398142717992279636 : Int) * 5297379025059803442063699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH5)) = q11EdgeS001G037082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P04LogY ^ 2) 4 1 q11EdgeS001G037082P04LogH5 q11EdgeS001G037082P04LogH4 q11EdgeS001G037082P04LogH5_exact hBridge32
theorem q11EdgeS001G037082P04LogH3_exact : hsum (q11EdgeS001G037082P04LogY ^ 2) 3 3 = q11EdgeS001G037082P04LogH3 := by
  have hBridge1 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt2 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge6 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge8 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P04LogH3 = N3.frac (32388981774489380494815678125885244109264399511) (220466410489343294466419326950580598676044685677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P04LogH4 = N3.frac (605673398142717992279636) (5297379025059803442063699) := rfl
  have hInt19 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5297379025059803442063699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31495201498477613495202760992940085525149240811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1897303187958746771025 : Int) * (605673398142717992279636 : Int) * (31495201498477613495202760992940085525149240811 : Int) = (127682896573109571373273876135022654873594100 : Int) * 53508879041008115576401 * 5297379025059803442063699 := rfl
  have hBridge23 : ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH4) = N3.frac (127682896573109571373273876135022654873594100) (31495201498477613495202760992940085525149240811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31495201498477613495202760992940085525149240811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (220466410489343294466419326950580598676044685677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31495201498477613495202760992940085525149240811 + (127682896573109571373273876135022654873594100 : Int) * 7) * (220466410489343294466419326950580598676044685677 : Int) = (32388981774489380494815678125885244109264399511 : Int) * 7 * 31495201498477613495202760992940085525149240811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH4)) = N3.frac (32388981774489380494815678125885244109264399511) (220466410489343294466419326950580598676044685677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (220466410489343294466419326950580598676044685677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (220466410489343294466419326950580598676044685677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32388981774489380494815678125885244109264399511 : Int) * 220466410489343294466419326950580598676044685677 = (32388981774489380494815678125885244109264399511 : Int) * 220466410489343294466419326950580598676044685677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH4)) = q11EdgeS001G037082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P04LogY ^ 2) 3 2 q11EdgeS001G037082P04LogH4 q11EdgeS001G037082P04LogH3 q11EdgeS001G037082P04LogH4_exact hBridge32
theorem q11EdgeS001G037082P04LogH2_exact : hsum (q11EdgeS001G037082P04LogY ^ 2) 2 4 = q11EdgeS001G037082P04LogH2 := by
  have hBridge1 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt2 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge6 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge8 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P04LogH2 = N3.frac (12104169083356895418144000352252634950857202878787885390232885918752352) (58984552457397565875631284477429039529273051327006609779260508619542385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P04LogH3 = N3.frac (32388981774489380494815678125885244109264399511) (220466410489343294466419326950580598676044685677) := rfl
  have hInt19 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (220466410489343294466419326950580598676044685677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11796910491479513175126256895485807905854610265401321955852101723908477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1897303187958746771025 : Int) * (32388981774489380494815678125885244109264399511 : Int) * (11796910491479513175126256895485807905854610265401321955852101723908477 : Int) = (61451718375476448603548691353365409000518522677312686876156838968775 : Int) * 53508879041008115576401 * 220466410489343294466419326950580598676044685677 := rfl
  have hBridge23 : ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH3) = N3.frac (61451718375476448603548691353365409000518522677312686876156838968775) (11796910491479513175126256895485807905854610265401321955852101723908477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11796910491479513175126256895485807905854610265401321955852101723908477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58984552457397565875631284477429039529273051327006609779260508619542385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11796910491479513175126256895485807905854610265401321955852101723908477 + (61451718375476448603548691353365409000518522677312686876156838968775 : Int) * 5) * (58984552457397565875631284477429039529273051327006609779260508619542385 : Int) = (12104169083356895418144000352252634950857202878787885390232885918752352 : Int) * 5 * 11796910491479513175126256895485807905854610265401321955852101723908477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH3)) = N3.frac (12104169083356895418144000352252634950857202878787885390232885918752352) (58984552457397565875631284477429039529273051327006609779260508619542385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58984552457397565875631284477429039529273051327006609779260508619542385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58984552457397565875631284477429039529273051327006609779260508619542385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12104169083356895418144000352252634950857202878787885390232885918752352 : Int) * 58984552457397565875631284477429039529273051327006609779260508619542385 = (12104169083356895418144000352252634950857202878787885390232885918752352 : Int) * 58984552457397565875631284477429039529273051327006609779260508619542385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH3)) = q11EdgeS001G037082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P04LogY ^ 2) 2 3 q11EdgeS001G037082P04LogH3 q11EdgeS001G037082P04LogH2 q11EdgeS001G037082P04LogH3_exact hBridge32
theorem q11EdgeS001G037082P04LogH1_exact : hsum (q11EdgeS001G037082P04LogY ^ 2) 1 5 = q11EdgeS001G037082P04LogH1 := by
  have hBridge1 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt2 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge6 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge8 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P04LogH1 = N3.frac (645018623699843713961713710798184632071756906018434756240263084171283277204557459239399571757) (1893718369638530611037358271717023892191576973708882250285983789636516170084382080160275153831) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P04LogH2 = N3.frac (12104169083356895418144000352252634950857202878787885390232885918752352) (58984552457397565875631284477429039529273051327006609779260508619542385) := rfl
  have hInt19 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58984552457397565875631284477429039529273051327006609779260508619542385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (631239456546176870345786090572341297397192324569627416761994596545505390028127360053425051277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1897303187958746771025 : Int) * (12104169083356895418144000352252634950857202878787885390232885918752352 : Int) * (631239456546176870345786090572341297397192324569627416761994596545505390028127360053425051277 : Int) = (4593055717888947871975873408614444891521527149602446492756162541925962392143366395324840160 : Int) * 53508879041008115576401 * 58984552457397565875631284477429039529273051327006609779260508619542385 := rfl
  have hBridge23 : ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH2) = N3.frac (4593055717888947871975873408614444891521527149602446492756162541925962392143366395324840160) (631239456546176870345786090572341297397192324569627416761994596545505390028127360053425051277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (631239456546176870345786090572341297397192324569627416761994596545505390028127360053425051277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1893718369638530611037358271717023892191576973708882250285983789636516170084382080160275153831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 631239456546176870345786090572341297397192324569627416761994596545505390028127360053425051277 + (4593055717888947871975873408614444891521527149602446492756162541925962392143366395324840160 : Int) * 3) * (1893718369638530611037358271717023892191576973708882250285983789636516170084382080160275153831 : Int) = (645018623699843713961713710798184632071756906018434756240263084171283277204557459239399571757 : Int) * 3 * 631239456546176870345786090572341297397192324569627416761994596545505390028127360053425051277 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH2)) = N3.frac (645018623699843713961713710798184632071756906018434756240263084171283277204557459239399571757) (1893718369638530611037358271717023892191576973708882250285983789636516170084382080160275153831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1893718369638530611037358271717023892191576973708882250285983789636516170084382080160275153831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1893718369638530611037358271717023892191576973708882250285983789636516170084382080160275153831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (645018623699843713961713710798184632071756906018434756240263084171283277204557459239399571757 : Int) * 1893718369638530611037358271717023892191576973708882250285983789636516170084382080160275153831 = (645018623699843713961713710798184632071756906018434756240263084171283277204557459239399571757 : Int) * 1893718369638530611037358271717023892191576973708882250285983789636516170084382080160275153831 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH2)) = q11EdgeS001G037082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P04LogY ^ 2) 1 4 q11EdgeS001G037082P04LogH2 q11EdgeS001G037082P04LogH1 q11EdgeS001G037082P04LogH2_exact hBridge32
theorem q11EdgeS001G037082P04LogH0_exact : hsum (q11EdgeS001G037082P04LogY ^ 2) 0 6 = q11EdgeS001G037082P04LogH0 := by
  have hBridge1 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt2 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge6 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge8 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P04LogH0 = N3.frac (34184847689920568902569764155483740823217614163995816980544513019522750674665254365970635222976635485615963014761052) (33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P04LogH1 = N3.frac (645018623699843713961713710798184632071756906018434756240263084171283277204557459239399571757) (1893718369638530611037358271717023892191576973708882250285983789636516170084382080160275153831) := rfl
  have hInt19 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1893718369638530611037358271717023892191576973708882250285983789636516170084382080160275153831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1897303187958746771025 : Int) * (645018623699843713961713710798184632071756906018434756240263084171283277204557459239399571757 : Int) * (33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 : Int) = (407931963679492244208230173012309582315798993969536777836712666328870072255245649463328285306947893813597178646975 : Int) * 53508879041008115576401 * 1893718369638530611037358271717023892191576973708882250285983789636516170084382080160275153831 := rfl
  have hBridge23 : ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH1) = N3.frac (407931963679492244208230173012309582315798993969536777836712666328870072255245649463328285306947893813597178646975) (33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 + (407931963679492244208230173012309582315798993969536777836712666328870072255245649463328285306947893813597178646975 : Int) * 1) * (33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 : Int) = (34184847689920568902569764155483740823217614163995816980544513019522750674665254365970635222976635485615963014761052 : Int) * 1 * 33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH1)) = N3.frac (34184847689920568902569764155483740823217614163995816980544513019522750674665254365970635222976635485615963014761052) (33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34184847689920568902569764155483740823217614163995816980544513019522750674665254365970635222976635485615963014761052 : Int) * 33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 = (34184847689920568902569764155483740823217614163995816980544513019522750674665254365970635222976635485615963014761052 : Int) * 33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P04LogY ^ 2) * q11EdgeS001G037082P04LogH1)) = q11EdgeS001G037082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P04LogY ^ 2) 0 5 q11EdgeS001G037082P04LogH1 q11EdgeS001G037082P04LogH0 q11EdgeS001G037082P04LogH1_exact hBridge32
theorem q11EdgeS001G037082P04LogP0_exact : (q11EdgeS001G037082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P04LogP0 := by
  have hBridge1 : q11EdgeS001G037082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082P04LogP1_exact : (q11EdgeS001G037082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P04LogP1 := by
  have hBridge1 : q11EdgeS001G037082P04LogP1 = N3.frac (1897303187958746771025) (53508879041008115576401) := rfl
  have hBridge2 : q11EdgeS001G037082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt4 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge8 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge10 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1897303187958746771025 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 1 * 53508879041008115576401 := rfl
  have hBridge15 : (q11EdgeS001G037082P04LogP0 * (q11EdgeS001G037082P04LogY ^ 2)) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1897303187958746771025 : Int) * 53508879041008115576401 = (1897303187958746771025 : Int) * 53508879041008115576401 := rfl
  have hBridge19 : (q11EdgeS001G037082P04LogP0 * (q11EdgeS001G037082P04LogY ^ 2)) = q11EdgeS001G037082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P04LogY ^ 2) 0 q11EdgeS001G037082P04LogP0 q11EdgeS001G037082P04LogP1 q11EdgeS001G037082P04LogP0_exact hBridge19
theorem q11EdgeS001G037082P04LogP2_exact : (q11EdgeS001G037082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P04LogP2 := by
  have hBridge1 : q11EdgeS001G037082P04LogP2 = N3.frac (3599759387038423578302578884300863779550625) (2863200136225237590472978272085462320468112801) := rfl
  have hBridge2 : q11EdgeS001G037082P04LogP1 = N3.frac (1897303187958746771025) (53508879041008115576401) := rfl
  have hBridge3 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt4 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge8 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge10 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge9.trans hBridge8
  have hInt11 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2863200136225237590472978272085462320468112801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1897303187958746771025 : Int) * (1897303187958746771025 : Int) * (2863200136225237590472978272085462320468112801 : Int) = (3599759387038423578302578884300863779550625 : Int) * 53508879041008115576401 * 53508879041008115576401 := rfl
  have hBridge15 : (q11EdgeS001G037082P04LogP1 * (q11EdgeS001G037082P04LogY ^ 2)) = N3.frac (3599759387038423578302578884300863779550625) (2863200136225237590472978272085462320468112801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2863200136225237590472978272085462320468112801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2863200136225237590472978272085462320468112801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3599759387038423578302578884300863779550625 : Int) * 2863200136225237590472978272085462320468112801 = (3599759387038423578302578884300863779550625 : Int) * 2863200136225237590472978272085462320468112801 := rfl
  have hBridge19 : (q11EdgeS001G037082P04LogP1 * (q11EdgeS001G037082P04LogY ^ 2)) = q11EdgeS001G037082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P04LogY ^ 2) 1 q11EdgeS001G037082P04LogP1 q11EdgeS001G037082P04LogP2 q11EdgeS001G037082P04LogP1_exact hBridge19
theorem q11EdgeS001G037082P04LogP3_exact : (q11EdgeS001G037082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P04LogP3 := by
  have hBridge1 : q11EdgeS001G037082P04LogP3 = N3.frac (6829834960912425235359448810806756871548066453604414144270640625) (153206629759474197079561777863452050725384548901315869556520801609201) := rfl
  have hBridge2 : q11EdgeS001G037082P04LogP2 = N3.frac (3599759387038423578302578884300863779550625) (2863200136225237590472978272085462320468112801) := rfl
  have hBridge3 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt4 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge8 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge10 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge9.trans hBridge8
  have hInt11 : (2863200136225237590472978272085462320468112801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (153206629759474197079561777863452050725384548901315869556520801609201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3599759387038423578302578884300863779550625 : Int) * (1897303187958746771025 : Int) * (153206629759474197079561777863452050725384548901315869556520801609201 : Int) = (6829834960912425235359448810806756871548066453604414144270640625 : Int) * 2863200136225237590472978272085462320468112801 * 53508879041008115576401 := rfl
  have hBridge15 : (q11EdgeS001G037082P04LogP2 * (q11EdgeS001G037082P04LogY ^ 2)) = N3.frac (6829834960912425235359448810806756871548066453604414144270640625) (153206629759474197079561777863452050725384548901315869556520801609201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (153206629759474197079561777863452050725384548901315869556520801609201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (153206629759474197079561777863452050725384548901315869556520801609201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6829834960912425235359448810806756871548066453604414144270640625 : Int) * 153206629759474197079561777863452050725384548901315869556520801609201 = (6829834960912425235359448810806756871548066453604414144270640625 : Int) * 153206629759474197079561777863452050725384548901315869556520801609201 := rfl
  have hBridge19 : (q11EdgeS001G037082P04LogP2 * (q11EdgeS001G037082P04LogY ^ 2)) = q11EdgeS001G037082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P04LogY ^ 2) 2 q11EdgeS001G037082P04LogP2 q11EdgeS001G037082P04LogP3 q11EdgeS001G037082P04LogP2_exact hBridge19
theorem q11EdgeS001G037082P04LogP4_exact : (q11EdgeS001G037082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P04LogP4 := by
  have hBridge1 : q11EdgeS001G037082P04LogP4 = N3.frac (12958267644571247042355152101509617056107050381960381998667919281850487077926937890625) (8197915020080219095399819358082354511651848371034122295610319435655914156209446234460065601) := rfl
  have hBridge2 : q11EdgeS001G037082P04LogP3 = N3.frac (6829834960912425235359448810806756871548066453604414144270640625) (153206629759474197079561777863452050725384548901315869556520801609201) := rfl
  have hBridge3 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt4 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge8 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge10 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge9.trans hBridge8
  have hInt11 : (153206629759474197079561777863452050725384548901315869556520801609201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8197915020080219095399819358082354511651848371034122295610319435655914156209446234460065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6829834960912425235359448810806756871548066453604414144270640625 : Int) * (1897303187958746771025 : Int) * (8197915020080219095399819358082354511651848371034122295610319435655914156209446234460065601 : Int) = (12958267644571247042355152101509617056107050381960381998667919281850487077926937890625 : Int) * 153206629759474197079561777863452050725384548901315869556520801609201 * 53508879041008115576401 := rfl
  have hBridge15 : (q11EdgeS001G037082P04LogP3 * (q11EdgeS001G037082P04LogY ^ 2)) = N3.frac (12958267644571247042355152101509617056107050381960381998667919281850487077926937890625) (8197915020080219095399819358082354511651848371034122295610319435655914156209446234460065601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8197915020080219095399819358082354511651848371034122295610319435655914156209446234460065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8197915020080219095399819358082354511651848371034122295610319435655914156209446234460065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12958267644571247042355152101509617056107050381960381998667919281850487077926937890625 : Int) * 8197915020080219095399819358082354511651848371034122295610319435655914156209446234460065601 = (12958267644571247042355152101509617056107050381960381998667919281850487077926937890625 : Int) * 8197915020080219095399819358082354511651848371034122295610319435655914156209446234460065601 := rfl
  have hBridge19 : (q11EdgeS001G037082P04LogP3 * (q11EdgeS001G037082P04LogY ^ 2)) = q11EdgeS001G037082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P04LogY ^ 2) 3 q11EdgeS001G037082P04LogP3 q11EdgeS001G037082P04LogP4 q11EdgeS001G037082P04LogP3_exact hBridge19
theorem q11EdgeS001G037082P04LogP5_exact : (q11EdgeS001G037082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P04LogP5 := by
  have hBridge1 : q11EdgeS001G037082P04LogP5 = N3.frac (24585762512467707524335169540479527440296552883389900884251582158812083853182587985819809175377443369140625) (438661243197936060498201740032096509622101495714627015619581822768751696135194918396198791398307631062368387482001) := rfl
  have hBridge2 : q11EdgeS001G037082P04LogP4 = N3.frac (12958267644571247042355152101509617056107050381960381998667919281850487077926937890625) (8197915020080219095399819358082354511651848371034122295610319435655914156209446234460065601) := rfl
  have hBridge3 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt4 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge8 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge10 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge9.trans hBridge8
  have hInt11 : (8197915020080219095399819358082354511651848371034122295610319435655914156209446234460065601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (438661243197936060498201740032096509622101495714627015619581822768751696135194918396198791398307631062368387482001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12958267644571247042355152101509617056107050381960381998667919281850487077926937890625 : Int) * (1897303187958746771025 : Int) * (438661243197936060498201740032096509622101495714627015619581822768751696135194918396198791398307631062368387482001 : Int) = (24585762512467707524335169540479527440296552883389900884251582158812083853182587985819809175377443369140625 : Int) * 8197915020080219095399819358082354511651848371034122295610319435655914156209446234460065601 * 53508879041008115576401 := rfl
  have hBridge15 : (q11EdgeS001G037082P04LogP4 * (q11EdgeS001G037082P04LogY ^ 2)) = N3.frac (24585762512467707524335169540479527440296552883389900884251582158812083853182587985819809175377443369140625) (438661243197936060498201740032096509622101495714627015619581822768751696135194918396198791398307631062368387482001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (438661243197936060498201740032096509622101495714627015619581822768751696135194918396198791398307631062368387482001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (438661243197936060498201740032096509622101495714627015619581822768751696135194918396198791398307631062368387482001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24585762512467707524335169540479527440296552883389900884251582158812083853182587985819809175377443369140625 : Int) * 438661243197936060498201740032096509622101495714627015619581822768751696135194918396198791398307631062368387482001 = (24585762512467707524335169540479527440296552883389900884251582158812083853182587985819809175377443369140625 : Int) * 438661243197936060498201740032096509622101495714627015619581822768751696135194918396198791398307631062368387482001 := rfl
  have hBridge19 : (q11EdgeS001G037082P04LogP4 * (q11EdgeS001G037082P04LogY ^ 2)) = q11EdgeS001G037082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P04LogY ^ 2) 4 q11EdgeS001G037082P04LogP4 q11EdgeS001G037082P04LogP5 q11EdgeS001G037082P04LogP4_exact hBridge19
theorem q11EdgeS001G037082P04LogP6_exact : (q11EdgeS001G037082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P04LogP6 := by
  have hBridge1 : q11EdgeS001G037082P04LogP6 = N3.frac (46646645593301629142520903118877573327509281974271901856692865768577503497263148422394181157333165766557317029455246347900390625) (23472271402256604670883665597057665705351663173835200429545669855173913559696082717165450353907705594303101199958598045085658351127858401) := rfl
  have hBridge2 : q11EdgeS001G037082P04LogP5 = N3.frac (24585762512467707524335169540479527440296552883389900884251582158812083853182587985819809175377443369140625) (438661243197936060498201740032096509622101495714627015619581822768751696135194918396198791398307631062368387482001) := rfl
  have hBridge3 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hInt4 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge8 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge10 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge9.trans hBridge8
  have hInt11 : (438661243197936060498201740032096509622101495714627015619581822768751696135194918396198791398307631062368387482001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23472271402256604670883665597057665705351663173835200429545669855173913559696082717165450353907705594303101199958598045085658351127858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24585762512467707524335169540479527440296552883389900884251582158812083853182587985819809175377443369140625 : Int) * (1897303187958746771025 : Int) * (23472271402256604670883665597057665705351663173835200429545669855173913559696082717165450353907705594303101199958598045085658351127858401 : Int) = (46646645593301629142520903118877573327509281974271901856692865768577503497263148422394181157333165766557317029455246347900390625 : Int) * 438661243197936060498201740032096509622101495714627015619581822768751696135194918396198791398307631062368387482001 * 53508879041008115576401 := rfl
  have hBridge15 : (q11EdgeS001G037082P04LogP5 * (q11EdgeS001G037082P04LogY ^ 2)) = N3.frac (46646645593301629142520903118877573327509281974271901856692865768577503497263148422394181157333165766557317029455246347900390625) (23472271402256604670883665597057665705351663173835200429545669855173913559696082717165450353907705594303101199958598045085658351127858401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23472271402256604670883665597057665705351663173835200429545669855173913559696082717165450353907705594303101199958598045085658351127858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23472271402256604670883665597057665705351663173835200429545669855173913559696082717165450353907705594303101199958598045085658351127858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46646645593301629142520903118877573327509281974271901856692865768577503497263148422394181157333165766557317029455246347900390625 : Int) * 23472271402256604670883665597057665705351663173835200429545669855173913559696082717165450353907705594303101199958598045085658351127858401 = (46646645593301629142520903118877573327509281974271901856692865768577503497263148422394181157333165766557317029455246347900390625 : Int) * 23472271402256604670883665597057665705351663173835200429545669855173913559696082717165450353907705594303101199958598045085658351127858401 := rfl
  have hBridge19 : (q11EdgeS001G037082P04LogP5 * (q11EdgeS001G037082P04LogY ^ 2)) = q11EdgeS001G037082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P04LogY ^ 2) 5 q11EdgeS001G037082P04LogP5 q11EdgeS001G037082P04LogP6 q11EdgeS001G037082P04LogP5_exact hBridge19
def q11EdgeS001G037082P04LogPositive : QI := ⟨((2158525099 : Rat) / 2147483648), ((1105164852397 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P04LogPositive_exact : logPos q11EdgeS001G037082P04LogArgument q11EdgeS001G037082P04LogK = q11EdgeS001G037082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082P04LogArgument q11EdgeS001G037082P04LogK q11EdgeS001G037082P04LogDown q11EdgeS001G037082P04LogUp q11EdgeS001G037082P04LogY q11EdgeS001G037082P04LogH0 q11EdgeS001G037082P04LogP6 q11EdgeS001G037082P04LogPositive
    q11EdgeS001G037082P04LogDown_exact q11EdgeS001G037082P04LogUp_exact q11EdgeS001G037082P04LogY_exact q11EdgeS001G037082P04LogH0_exact q11EdgeS001G037082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P04LogDown = N3.frac (93880909577) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G037082P04LogUp = N3.frac (751047276617) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082P04LogY = N3.frac (-43558043895) (231319863049) := rfl
  have hBridge7 : q11EdgeS001G037082P04LogH0 = N3.frac (34184847689920568902569764155483740823217614163995816980544513019522750674665254365970635222976635485615963014761052) (33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077) := rfl
  have hBridge8 : q11EdgeS001G037082P04LogP6 = N3.frac (46646645593301629142520903118877573327509281974271901856692865768577503497263148422394181157333165766557317029455246347900390625) (23472271402256604670883665597057665705351663173835200429545669855173913559696082717165450353907705594303101199958598045085658351127858401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (93880909577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93880909576 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (231319863049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231319863048 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-43558043895 : Int) * 1 < (0 : Int) * 231319863049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43558043894 rfl
  have hBridge16 : q11EdgeS001G037082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G037082P04LogY) = N3.frac (43558043895) (231319863049) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-43558043895) (231319863049))
  have hInt18 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-43558043895 : Int) * (34184847689920568902569764155483740823217614163995816980544513019522750674665254365970635222976635485615963014761052 : Int) * (7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773 : Int) = (-1489025096221449489321505765384358387736516272892503524634944259105770965838210014104289323323449401041874758109658435952377540 : Int) * 231319863049 * 33776915726241076658361533982471431240901815170026280202707800353193880602410008716507306937669687591802365836114077 := rfl
  have hBridge22 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogH0) = N3.frac (-1489025096221449489321505765384358387736516272892503524634944259105770965838210014104289323323449401041874758109658435952377540) (7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1489025096221449489321505765384358387736516272892503524634944259105770965838210014104289323323449401041874758109658435952377540 : Int) * (7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773 : Int) = (-2978050192442898978643011530768716775473032545785007049269888518211541931676420028208578646646898802083749516219316871904755080 : Int) * 1 * 7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogH0)) = N3.frac (-2978050192442898978643011530768716775473032545785007049269888518211541931676420028208578646646898802083749516219316871904755080) (7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23472271402256604670883665597057665705351663173835200429545669855173913559696082717165450353907705594303101199958598045085658351127858401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5429602606218956982024543243722492048317570711755935243457970324189797348706261940196487777340339040060004524170410464259253617256899360007984124649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43558043895 : Int) * (46646645593301629142520903118877573327509281974271901856692865768577503497263148422394181157333165766557317029455246347900390625 : Int) * (5429602606218956982024543243722492048317570711755935243457970324189797348706261940196487777340339040060004524170410464259253617256899360007984124649 : Int) = (2031836636307540680164936709007111742130730515255267761738959846681041809043304231348545743843699935599014938202442628359883655931396484375 : Int) * 231319863049 * 23472271402256604670883665597057665705351663173835200429545669855173913559696082717165450353907705594303101199958598045085658351127858401 := rfl
  have hBridge32 : ((-q11EdgeS001G037082P04LogY) * q11EdgeS001G037082P04LogP6) = N3.frac (2031836636307540680164936709007111742130730515255267761738959846681041809043304231348545743843699935599014938202442628359883655931396484375) (5429602606218956982024543243722492048317570711755935243457970324189797348706261940196487777340339040060004524170410464259253617256899360007984124649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (231319863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-43558043895 : Int) * (-43558043895 : Int) * (53508879041008115576401 : Int) = (1897303187958746771025 : Int) * 231319863049 * 231319863049 := rfl
  have hBridge37 : (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) = N3.frac (1897303187958746771025) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G037082P04LogY ^ 2) = (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogY) := pow_two q11EdgeS001G037082P04LogY
  have hBridge39 : (q11EdgeS001G037082P04LogY ^ 2) = N3.frac (1897303187958746771025) (53508879041008115576401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 53508879041008115576401 - (1897303187958746771025 : Int) * 1) * (53508879041008115576401 : Int) = (51611575853049368805376 : Int) * 1 * 53508879041008115576401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G037082P04LogY ^ 2)) = N3.frac (51611575853049368805376) (53508879041008115576401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5429602606218956982024543243722492048317570711755935243457970324189797348706261940196487777340339040060004524170410464259253617256899360007984124649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (53508879041008115576401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5237081243059145527983642864051139331036033388329444548753163992815451046330362674297970245280605403936845437697863988592171276345635858188729319424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (51611575853049368805376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2031836636307540680164936709007111742130730515255267761738959846681041809043304231348545743843699935599014938202442628359883655931396484375 : Int) * 53508879041008115576401 * (5237081243059145527983642864051139331036033388329444548753163992815451046330362674297970245280605403936845437697863988592171276345635858188729319424 : Int) = (2031836636307540680164936709007111742130730515255267761738959846681041809043304231348545743843699935599014938202442628359883655931396484375 : Int) * 5429602606218956982024543243722492048317570711755935243457970324189797348706261940196487777340339040060004524170410464259253617256899360007984124649 * (51611575853049368805376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G037082P04LogY) * q11EdgeS001G037082P04LogP6) / ((1 : Rat) - (q11EdgeS001G037082P04LogY ^ 2))) = N3.frac (2031836636307540680164936709007111742130730515255267761738959846681041809043304231348545743843699935599014938202442628359883655931396484375) (5237081243059145527983642864051139331036033388329444548753163992815451046330362674297970245280605403936845437697863988592171276345635858188729319424) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5237081243059145527983642864051139331036033388329444548753163992815451046330362674297970245280605403936845437697863988592171276345635858188729319424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2618540621529572763991821432025569665518016694164722274376581996407725523165181337148985122640302701968422718848931994296085638172817929094364659712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2031836636307540680164936709007111742130730515255267761738959846681041809043304231348545743843699935599014938202442628359883655931396484375 : Int) * (2618540621529572763991821432025569665518016694164722274376581996407725523165181337148985122640302701968422718848931994296085638172817929094364659712 : Int) = (2031836636307540680164936709007111742130730515255267761738959846681041809043304231348545743843699935599014938202442628359883655931396484375 : Int) * 1 * 5237081243059145527983642864051139331036033388329444548753163992815451046330362674297970245280605403936845437697863988592171276345635858188729319424 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G037082P04LogY) * q11EdgeS001G037082P04LogP6) / ((1 : Rat) - (q11EdgeS001G037082P04LogY ^ 2)))) = N3.frac (2031836636307540680164936709007111742130730515255267761738959846681041809043304231348545743843699935599014938202442628359883655931396484375) (2618540621529572763991821432025569665518016694164722274376581996407725523165181337148985122640302701968422718848931994296085638172817929094364659712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G037082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G037082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G037082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G037082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((751047276617 : Int) * 137438953472 - (93880909577 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G037082P04LogUp - q11EdgeS001G037082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751047276616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (93880909577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (751047276616 : Int) = (1 : Int) * 1099511627776 * (93880909577 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G037082P04LogUp - q11EdgeS001G037082P04LogDown) / q11EdgeS001G037082P04LogDown) = N3.frac (1) (751047276616) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2618540621529572763991821432025569665518016694164722274376581996407725523165181337148985122640302701968422718848931994296085638172817929094364659712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28803946836825300403910035752281266320698183635811945018142401960484980754816994708638836349043329721652649907338251937256942019900997220038011256832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2978050192442898978643011530768716775473032545785007049269888518211541931676420028208578646646898802083749516219316871904755080 : Int) * 2618540621529572763991821432025569665518016694164722274376581996407725523165181337148985122640302701968422718848931994296085638172817929094364659712 - (2031836636307540680164936709007111742130730515255267761738959846681041809043304231348545743843699935599014938202442628359883655931396484375 : Int) * 7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773) * (28803946836825300403910035752281266320698183635811945018142401960484980754816994708638836349043329721652649907338251937256942019900997220038011256832 : Int) = (-10978704551025556627082996728549527032910017292500762895495226332605912704631495498233293173156400280859283065657690512460691555729278944956323278845 : Int) * 7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773 * 2618540621529572763991821432025569665518016694164722274376581996407725523165181337148985122640302701968422718848931994296085638172817929094364659712 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P04LogY) * q11EdgeS001G037082P04LogP6) / ((1 : Rat) - (q11EdgeS001G037082P04LogY ^ 2))))) = N3.frac (-10978704551025556627082996728549527032910017292500762895495226332605912704631495498233293173156400280859283065657690512460691555729278944956323278845) (28803946836825300403910035752281266320698183635811945018142401960484980754816994708638836349043329721652649907338251937256942019900997220038011256832) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G037082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28803946836825300403910035752281266320698183635811945018142401960484980754816994708638836349043329721652649907338251937256942019900997220038011256832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13734792154705667688326852680340417061184970682054493435927582721941461923035142282790582823297180996729206994694829910877676973295687303561216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10978704551025556627082996728549527032910017292500762895495226332605912704631495498233293173156400280859283065657690512460691555729278944956323278845 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 28803946836825300403910035752281266320698183635811945018142401960484980754816994708638836349043329721652649907338251937256942019900997220038011256832) * (13734792154705667688326852680340417061184970682054493435927582721941461923035142282790582823297180996729206994694829910877676973295687303561216000000000000000000000 : Int) = (13805410636359437692698063979873232695110873227682820166890570818178194460459970002544953138906006370841952860737486760302862528362730693191259590282342509716151519 : Int) * 28803946836825300403910035752281266320698183635811945018142401960484980754816994708638836349043329721652649907338251937256942019900997220038011256832 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P04LogY) * q11EdgeS001G037082P04LogP6) / ((1 : Rat) - (q11EdgeS001G037082P04LogY ^ 2))))) + ((q11EdgeS001G037082P04LogK : Rat) * L2.lo)) = N3.frac (13805410636359437692698063979873232695110873227682820166890570818178194460459970002544953138906006370841952860737486760302862528362730693191259590282342509716151519) (13734792154705667688326852680340417061184970682054493435927582721941461923035142282790582823297180996729206994694829910877676973295687303561216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2618540621529572763991821432025569665518016694164722274376581996407725523165181337148985122640302701968422718848931994296085638172817929094364659712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (28803946836825300403910035752281266320698183635811945018142401960484980754816994708638836349043329721652649907338251937256942019900997220038011256832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2978050192442898978643011530768716775473032545785007049269888518211541931676420028208578646646898802083749516219316871904755080 : Int) * 2618540621529572763991821432025569665518016694164722274376581996407725523165181337148985122640302701968422718848931994296085638172817929094364659712 + (2031836636307540680164936709007111742130730515255267761738959846681041809043304231348545743843699935599014938202442628359883655931396484375 : Int) * 7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773) * (28803946836825300403910035752281266320698183635811945018142401960484980754816994708638836349043329721652649907338251937256942019900997220038011256832 : Int) = (-10978704506325150628317101764920919434753558965624691559879335574348796077648575699280600083488393916297884482479361872006953731811838514465600622595 : Int) * 7813271520011700228170500601554851041200428012385989786221268336664842290694340835649366506429559712934337880284104669981040773 * 2618540621529572763991821432025569665518016694164722274376581996407725523165181337148985122640302701968422718848931994296085638172817929094364659712 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P04LogY) * q11EdgeS001G037082P04LogP6) / ((1 : Rat) - (q11EdgeS001G037082P04LogY ^ 2))))) = N3.frac (-10978704506325150628317101764920919434753558965624691559879335574348796077648575699280600083488393916297884482479361872006953731811838514465600622595) (28803946836825300403910035752281266320698183635811945018142401960484980754816994708638836349043329721652649907338251937256942019900997220038011256832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28803946836825300403910035752281266320698183635811945018142401960484980754816994708638836349043329721652649907338251937256942019900997220038011256832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751047276616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4114849548117900057701433678897323760099740519401706431163200280069282964973856386948405192720475674521807129619750276750991717128713888576858750976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10978704506325150628317101764920919434753558965624691559879335574348796077648575699280600083488393916297884482479361872006953731811838514465600622595 : Int) * 751047276616 + (1 : Int) * 28803946836825300403910035752281266320698183635811945018142401960484980754816994708638836349043329721652649907338251937256942019900997220038011256832) * (4114849548117900057701433678897323760099740519401706431163200280069282964973856386948405192720475674521807129619750276750991717128713888576858750976 : Int) = (-1568386358040971274142733972618523504883875540073387384163268329550169173717042925962284923107094422317129173791789307528955154708432531770991507749 : Int) * 28803946836825300403910035752281266320698183635811945018142401960484980754816994708638836349043329721652649907338251937256942019900997220038011256832 * 751047276616 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P04LogY) * q11EdgeS001G037082P04LogP6) / ((1 : Rat) - (q11EdgeS001G037082P04LogY ^ 2))))) + ((q11EdgeS001G037082P04LogUp - q11EdgeS001G037082P04LogDown) / q11EdgeS001G037082P04LogDown)) = N3.frac (-1568386358040971274142733972618523504883875540073387384163268329550169173717042925962284923107094422317129173791789307528955154708432531770991507749) (4114849548117900057701433678897323760099740519401706431163200280069282964973856386948405192720475674521807129619750276750991717128713888576858750976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G037082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4114849548117900057701433678897323760099740519401706431163200280069282964973856386948405192720475674521807129619750276750991717128713888576858750976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1962113164957952526903836097191488151597852954579213347989654674563065989005020326112940403328168713818458142099261415839668139042241043365888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1568386358040971274142733972618523504883875540073387384163268329550169173717042925962284923107094422317129173791789307528955154708432531770991507749 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4114849548117900057701433678897323760099740519401706431163200280069282964973856386948405192720475674521807129619750276750991717128713888576858750976) * (1962113164957952526903836097191488151597852954579213347989654674563065989005020326112940403328168713818458142099261415839668139042241043365888000000000000000000000 : Int) = (1972201522527505682826627805261109406099855327243334594292547959294345668233532689720931886814620316824272676714120173695699114776739742082959109777831837339150743 : Int) * 4114849548117900057701433678897323760099740519401706431163200280069282964973856386948405192720475674521807129619750276750991717128713888576858750976 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P04LogY) * q11EdgeS001G037082P04LogP6) / ((1 : Rat) - (q11EdgeS001G037082P04LogY ^ 2))))) + ((q11EdgeS001G037082P04LogUp - q11EdgeS001G037082P04LogDown) / q11EdgeS001G037082P04LogDown)) + ((q11EdgeS001G037082P04LogK : Rat) * L2.hi)) = N3.frac (1972201522527505682826627805261109406099855327243334594292547959294345668233532689720931886814620316824272676714120173695699114776739742082959109777831837339150743) (1962113164957952526903836097191488151597852954579213347989654674563065989005020326112940403328168713818458142099261415839668139042241043365888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13734792154705667688326852680340417061184970682054493435927582721941461923035142282790582823297180996729206994694829910877676973295687303561216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1105164850688 : Int) * 13734792154705667688326852680340417061184970682054493435927582721941461923035142282790582823297180996729206994694829910877676973295687303561216000000000000000000000 ≤ (13805410636359437692698063979873232695110873227682820166890570818178194460459970002544953138906006370841952860737486760302862528362730693191259590282342509716151519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13666320761405732784821368296443855183904907131748447085706334401437318449242350490457176566316828879577001063164898087836970528470060899392636288366852373944991744 rfl
  have hInt115 : (13805410636359437692698063979873232695110873227682820166890570818178194460459970002544953138906006370841952860737486760302862528362730693191259590282342509716151519 : Int) * 1099511627776 < ((1105164850688 : Int)+1) * 13734792154705667688326852680340417061184970682054493435927582721941461923035142282790582823297180996729206994694829910877676973295687303561216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68471393299934903505484383896561877280063550306046350221248320504143473792791792333406256980352117152205931529931823040706444825626404168579711633147626055008255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P04LogY) * q11EdgeS001G037082P04LogP6) / ((1 : Rat) - (q11EdgeS001G037082P04LogY ^ 2))))) + ((q11EdgeS001G037082P04LogK : Rat) * L2.lo))) = N3.frac (1105164850688) 1099511627776 := root129_rdn_cert (1105164850688 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1962113164957952526903836097191488151597852954579213347989654674563065989005020326112940403328168713818458142099261415839668139042241043365888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1105164852397 : Int)-1) * 1962113164957952526903836097191488151597852954579213347989654674563065989005020326112940403328168713818458142099261415839668139042241043365888000000000000000000000 < (1972201522527505682826627805261109406099855327243334594292547959294345668233532689720931886814620316824272676714120173695699114776739742082959109777831837339150743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1519303115742667720737026600252522357375166596032274121770754460324934570381796781445892350695431567788246966773176092253041139430133081204113192766490009369837567 rfl
  have hInt119 : (1972201522527505682826627805261109406099855327243334594292547959294345668233532689720931886814620316824272676714120173695699114776739742082959109777831837339150743 : Int) * 1099511627776 ≤ (1105164852397 : Int) * 1962113164957952526903836097191488151597852954579213347989654674563065989005020326112940403328168713818458142099261415839668139042241043365888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 442810049215284806166809496938965794222686358546939226218900214238131418623223544667048052632737146030211175326085323586626999612107962161774807233509990630162432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P04LogY) * q11EdgeS001G037082P04LogP6) / ((1 : Rat) - (q11EdgeS001G037082P04LogY ^ 2))))) + ((q11EdgeS001G037082P04LogUp - q11EdgeS001G037082P04LogDown) / q11EdgeS001G037082P04LogDown)) + ((q11EdgeS001G037082P04LogK : Rat) * L2.hi))) = N3.frac (1105164852397) 1099511627776 := root129_rup_cert (1105164852397 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G037082P04LogPositive.lo = N3.frac (2158525099) (2147483648) := rfl
  have hBridge122 : q11EdgeS001G037082P04LogPositive.hi = N3.frac (1105164852397) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1105164850688 : Int) * 2147483648 = (2158525099 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P04LogY) * q11EdgeS001G037082P04LogP6) / ((1 : Rat) - (q11EdgeS001G037082P04LogY ^ 2))))) + ((q11EdgeS001G037082P04LogK : Rat) * L2.lo))) = q11EdgeS001G037082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1105164852397 : Int) * 1099511627776 = (1105164852397 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G037082P04LogY * q11EdgeS001G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P04LogY) * q11EdgeS001G037082P04LogP6) / ((1 : Rat) - (q11EdgeS001G037082P04LogY ^ 2))))) + ((q11EdgeS001G037082P04LogUp - q11EdgeS001G037082P04LogDown) / q11EdgeS001G037082P04LogDown)) + ((q11EdgeS001G037082P04LogK : Rat) * L2.hi))) = q11EdgeS001G037082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G037082P04LogValue : QI := ⟨((2158525099 : Rat) / 2147483648), ((1105164852397 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P04LogValue_exact : logI q11EdgeS001G037082P04LogArgument = q11EdgeS001G037082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082P04LogArgument q11EdgeS001G037082P04LogK q11EdgeS001G037082P04LogPositive q11EdgeS001G037082P04LogValue q11EdgeS001G037082P04LogK_exact q11EdgeS001G037082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P04LogArgument = N3.frac (16794934518993586069938041701934022794521) (6146825361834258508822600571388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt7 : (0 : Int) * 6146825361834258508822600571388025000000 < (16794934518993586069938041701934022794521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16794934518993586069938041701934022794520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P04LogPositive.lo = N3.frac (2158525099) (2147483648) := rfl
  have hBridge10 : q11EdgeS001G037082P04LogPositive.hi = N3.frac (1105164852397) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G037082P04LogValue.lo = N3.frac (2158525099) (2147483648) := rfl
  have hBridge12 : q11EdgeS001G037082P04LogValue.hi = N3.frac (1105164852397) (1099511627776) := rfl
  have hInt13 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2158525099 : Int) * 2147483648 = (2158525099 : Int) * 2147483648 := rfl
  have hBridge16 : q11EdgeS001G037082P04LogPositive.lo = q11EdgeS001G037082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1105164852397 : Int) * 1099511627776 = (1105164852397 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G037082P04LogPositive.hi = q11EdgeS001G037082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082P04AtanMagnitude : Rat := ((129157171555197625211 : Rat) / 10647044418750000000)
def q11EdgeS001G037082P04AtanReduced : Rat := ((10647044418750000000 : Rat) / 129157171555197625211)
def q11EdgeS001G037082P04AtanRatio : Rat := ((10647044418750000000 : Rat) / 129157171555197625211)
def q11EdgeS001G037082P04AtanDown : Rat := ((22659502757 : Rat) / 274877906944)
def q11EdgeS001G037082P04AtanUp : Rat := ((90638011029 : Rat) / 1099511627776)
def q11EdgeS001G037082P04AtanIndex : Nat := 0
theorem q11EdgeS001G037082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082P04AtanArgument = q11EdgeS001G037082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082P04AtanArgument = N3.frac (129157171555197625211) (10647044418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (0 : Int) * 10647044418750000000 ≤ (129157171555197625211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129157171555197625211 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082P04AtanMagnitude = N3.frac (129157171555197625211) (10647044418750000000) := rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129157171555197625211 : Int) * 10647044418750000000 = (129157171555197625211 : Int) * 10647044418750000000 := rfl
  have hBridge11 : q11EdgeS001G037082P04AtanArgument = q11EdgeS001G037082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082P04AtanMagnitude = q11EdgeS001G037082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G037082P04AtanMagnitude = N3.frac (129157171555197625211) (10647044418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (1 : Int) * 10647044418750000000 < (129157171555197625211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118510127136447625210 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129157171555197625211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129157171555197625211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10647044418750000000 * (129157171555197625211 : Int) = (10647044418750000000 : Int) * 1 * (129157171555197625211 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082P04AtanMagnitude) = N3.frac (10647044418750000000) (129157171555197625211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082P04AtanReduced = N3.frac (10647044418750000000) (129157171555197625211) := rfl
  have hInt14 : (129157171555197625211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129157171555197625211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10647044418750000000 : Int) * 129157171555197625211 = (10647044418750000000 : Int) * 129157171555197625211 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082P04AtanMagnitude) = q11EdgeS001G037082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082P04AtanIndex_exact : atIdx q11EdgeS001G037082P04AtanReduced = q11EdgeS001G037082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G037082P04AtanReduced = N3.frac (10647044418750000000) (129157171555197625211) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129157171555197625211 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129157171555197625210 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10647044418750000000 : Int) * 8 < (1 : Int) * 129157171555197625211 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43980816205197625210 rfl
  have hBridge13 : q11EdgeS001G037082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082P04AtanIndex]
theorem q11EdgeS001G037082P04AtanRatio_exact : (q11EdgeS001G037082P04AtanReduced - (q11EdgeS001G037082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082P04AtanReduced * ((q11EdgeS001G037082P04AtanIndex : Rat) / 4)) = q11EdgeS001G037082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G037082P04AtanReduced = N3.frac (10647044418750000000) (129157171555197625211) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129157171555197625211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129157171555197625211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10647044418750000000 : Int) * 1 - (0 : Int) * 129157171555197625211) * (129157171555197625211 : Int) = (10647044418750000000 : Int) * 129157171555197625211 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082P04AtanReduced - ((q11EdgeS001G037082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (10647044418750000000) (129157171555197625211) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129157171555197625211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10647044418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129157171555197625211 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082P04AtanReduced * ((q11EdgeS001G037082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082P04AtanReduced * ((q11EdgeS001G037082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129157171555197625211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129157171555197625211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10647044418750000000 : Int) * 1 * (129157171555197625211 : Int) = (10647044418750000000 : Int) * 129157171555197625211 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P04AtanReduced - ((q11EdgeS001G037082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P04AtanReduced * ((q11EdgeS001G037082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10647044418750000000) (129157171555197625211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082P04AtanRatio = N3.frac (10647044418750000000) (129157171555197625211) := rfl
  have hInt35 : (129157171555197625211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129157171555197625211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10647044418750000000 : Int) * 129157171555197625211 = (10647044418750000000 : Int) * 129157171555197625211 := rfl
  have hBridge38 : ((q11EdgeS001G037082P04AtanReduced - ((q11EdgeS001G037082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P04AtanReduced * ((q11EdgeS001G037082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082P04AtanDown_exact : rdn q11EdgeS001G037082P04AtanRatio = q11EdgeS001G037082P04AtanDown := by
  have hBridge1 : q11EdgeS001G037082P04AtanRatio = N3.frac (10647044418750000000) (129157171555197625211) := rfl
  have hInt2 : 0 < (129157171555197625211 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (90638011028 : Int) * 129157171555197625211 ≤ (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97898010605971173092 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 < ((90638011028 : Int)+1) * 129157171555197625211 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31259160949226452118 rfl
  have hBridge5 : (rdn q11EdgeS001G037082P04AtanRatio) = N3.frac (90638011028) 1099511627776 := root129_rdn_cert (90638011028 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90638011028 : Int) * 274877906944 = (22659502757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082P04AtanRatio) = q11EdgeS001G037082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082P04AtanUp_exact : rup q11EdgeS001G037082P04AtanRatio = q11EdgeS001G037082P04AtanUp := by
  have hBridge1 : q11EdgeS001G037082P04AtanRatio = N3.frac (10647044418750000000) (129157171555197625211) := rfl
  have hInt2 : 0 < (129157171555197625211 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((90638011029 : Int)-1) * 129157171555197625211 < (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97898010605971173091 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 ≤ (90638011029 : Int) * 129157171555197625211 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31259160949226452119 rfl
  have hBridge5 : (rup q11EdgeS001G037082P04AtanRatio) = N3.frac (90638011029) 1099511627776 := root129_rup_cert (90638011029 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P04AtanUp = N3.frac (90638011029) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90638011029 : Int) * 1099511627776 = (90638011029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082P04AtanRatio) = q11EdgeS001G037082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082P04AtanH0 : Rat := ((8513746749687701268295462632536650021591296986480482666731353359067871143320189491477075788216883952840079856948138973 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G037082P04AtanH1 : Rat := ((37491678449102951674492615843376596094121037255246145984289308173022109746291461608090664216283 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G037082P04AtanH2 : Rat := ((297488522150495836011869543030952742657854601704860334644488965037633453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G037082P04AtanH3 : Rat := ((562219448168539431902948547830604500109304316239 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G037082P04AtanH4 : Rat := ((826515423398307142201055 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G037082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P04AtanP1 : Rat := ((513453065194490601049 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G037082P04AtanP2 : Rat := ((263634050157617815482429124266401279900401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G037082P04AtanP3 : Rat := ((135363711143066945330194989619057631961898884303116873346120649 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G037082P04AtanP4 : Rat := ((69502912402509346120414363494062370841857779750756094748258165290019797836479960801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G037082P04AtanP5 : Rat := ((35686483413012600664492653348849799494811461554847504627424772659226002022898944566679762459630449480249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G037082P04AtanP6 : Rat := ((18323334294423666303126779142997236717708996709035134573289379833333444109878710461589726498530472912039578731020657664181201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G037082P04AtanH6_exact : hsum (-q11EdgeS001G037082P04AtanDown ^ 2) 6 0 = q11EdgeS001G037082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge8 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (-513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082P04AtanH5_exact : hsum (-q11EdgeS001G037082P04AtanDown ^ 2) 5 1 = q11EdgeS001G037082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge8 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (-513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-513453065194490601049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH6)) = q11EdgeS001G037082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P04AtanDown ^ 2) 5 0 q11EdgeS001G037082P04AtanH6 q11EdgeS001G037082P04AtanH5 q11EdgeS001G037082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2c83b093e1d1143d : q11EdgeS001G037082P04AtanH4 = N3.frac (826515423398307142201055) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanH4_exact : hsum (-q11EdgeS001G037082P04AtanDown ^ 2) 4 2 = q11EdgeS001G037082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge8 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (-513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P04AtanH4 = N3.frac (826515423398307142201055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2c83b093e1d1143d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-513453065194490601049 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-513453065194490601049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH5) = N3.frac (-513453065194490601049) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-513453065194490601049 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826515423398307142201055 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH5)) = N3.frac (826515423398307142201055) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826515423398307142201055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826515423398307142201055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH5)) = q11EdgeS001G037082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P04AtanDown ^ 2) 4 1 q11EdgeS001G037082P04AtanH5 q11EdgeS001G037082P04AtanH4 q11EdgeS001G037082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f0abad91c1740679 : q11EdgeS001G037082P04AtanH3 = N3.frac (562219448168539431902948547830604500109304316239) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanH3_exact : hsum (-q11EdgeS001G037082P04AtanDown ^ 2) 3 3 = q11EdgeS001G037082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge8 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (-513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P04AtanH3 = N3.frac (562219448168539431902948547830604500109304316239) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f0abad91c1740679
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P04AtanH4 = N3.frac (826515423398307142201055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2c83b093e1d1143d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-513453065194490601049 : Int) * (826515423398307142201055 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-424376877574382999447528010199367699751906695 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH4) = N3.frac (-424376877574382999447528010199367699751906695) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-424376877574382999447528010199367699751906695 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562219448168539431902948547830604500109304316239 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH4)) = N3.frac (562219448168539431902948547830604500109304316239) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562219448168539431902948547830604500109304316239 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562219448168539431902948547830604500109304316239 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH4)) = q11EdgeS001G037082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P04AtanDown ^ 2) 3 2 q11EdgeS001G037082P04AtanH4 q11EdgeS001G037082P04AtanH3 q11EdgeS001G037082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fdc2b662997fea57 : q11EdgeS001G037082P04AtanH2 = N3.frac (297488522150495836011869543030952742657854601704860334644488965037633453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanH2_exact : hsum (-q11EdgeS001G037082P04AtanDown ^ 2) 2 4 = q11EdgeS001G037082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge8 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (-513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P04AtanH2 = N3.frac (297488522150495836011869543030952742657854601704860334644488965037633453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fdc2b662997fea57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P04AtanH3 = N3.frac (562219448168539431902948547830604500109304316239) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f0abad91c1740679
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-513453065194490601049 : Int) * (562219448168539431902948547830604500109304316239 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-288673298974091606279664050784184450286811130453906605197573081134711 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH3) = N3.frac (-288673298974091606279664050784184450286811130453906605197573081134711) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-288673298974091606279664050784184450286811130453906605197573081134711 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297488522150495836011869543030952742657854601704860334644488965037633453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH3)) = N3.frac (297488522150495836011869543030952742657854601704860334644488965037633453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297488522150495836011869543030952742657854601704860334644488965037633453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297488522150495836011869543030952742657854601704860334644488965037633453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH3)) = q11EdgeS001G037082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P04AtanDown ^ 2) 2 3 q11EdgeS001G037082P04AtanH3 q11EdgeS001G037082P04AtanH2 q11EdgeS001G037082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dd1544ca93e966fd : q11EdgeS001G037082P04AtanH1 = N3.frac (37491678449102951674492615843376596094121037255246145984289308173022109746291461608090664216283) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanH1_exact : hsum (-q11EdgeS001G037082P04AtanDown ^ 2) 1 5 = q11EdgeS001G037082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge8 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (-513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P04AtanH1 = N3.frac (37491678449102951674492615843376596094121037255246145984289308173022109746291461608090664216283) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dd1544ca93e966fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P04AtanH2 = N3.frac (297488522150495836011869543030952742657854601704860334644488965037633453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fdc2b662997fea57
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-513453065194490601049 : Int) * (297488522150495836011869543030952742657854601704860334644488965037633453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-152746393558351199748260478428712322110098659700355927466567331046856673335000722178519292197 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH2) = N3.frac (-152746393558351199748260478428712322110098659700355927466567331046856673335000722178519292197) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-152746393558351199748260478428712322110098659700355927466567331046856673335000722178519292197 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37491678449102951674492615843376596094121037255246145984289308173022109746291461608090664216283 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH2)) = N3.frac (37491678449102951674492615843376596094121037255246145984289308173022109746291461608090664216283) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37491678449102951674492615843376596094121037255246145984289308173022109746291461608090664216283 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37491678449102951674492615843376596094121037255246145984289308173022109746291461608090664216283 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH2)) = q11EdgeS001G037082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P04AtanDown ^ 2) 1 4 q11EdgeS001G037082P04AtanH2 q11EdgeS001G037082P04AtanH1 q11EdgeS001G037082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6a0c80254aaa8e39 : q11EdgeS001G037082P04AtanH0 = N3.frac (8513746749687701268295462632536650021591296986480482666731353359067871143320189491477075788216883952840079856948138973) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanH0_exact : hsum (-q11EdgeS001G037082P04AtanDown ^ 2) 0 6 = q11EdgeS001G037082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge8 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (-513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P04AtanH0 = N3.frac (8513746749687701268295462632536650021591296986480482666731353359067871143320189491477075788216883952840079856948138973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6a0c80254aaa8e39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P04AtanH1 = N3.frac (37491678449102951674492615843376596094121037255246145984289308173022109746291461608090664216283) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dd1544ca93e966fd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-513453065194490601049 : Int) * (37491678449102951674492615843376596094121037255246145984289308173022109746291461608090664216283 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-19250217218978136113716989150701343071284049279690627296198931289092977819675181557326247606630590622105517202680867 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH1) = N3.frac (-19250217218978136113716989150701343071284049279690627296198931289092977819675181557326247606630590622105517202680867) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-19250217218978136113716989150701343071284049279690627296198931289092977819675181557326247606630590622105517202680867 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8513746749687701268295462632536650021591296986480482666731353359067871143320189491477075788216883952840079856948138973 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH1)) = N3.frac (8513746749687701268295462632536650021591296986480482666731353359067871143320189491477075788216883952840079856948138973) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8513746749687701268295462632536650021591296986480482666731353359067871143320189491477075788216883952840079856948138973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8513746749687701268295462632536650021591296986480482666731353359067871143320189491477075788216883952840079856948138973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P04AtanDown ^ 2)) * q11EdgeS001G037082P04AtanH1)) = q11EdgeS001G037082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P04AtanDown ^ 2) 0 5 q11EdgeS001G037082P04AtanH1 q11EdgeS001G037082P04AtanH0 q11EdgeS001G037082P04AtanH1_exact hBridge33
theorem q11EdgeS001G037082P04AtanP0_exact : (q11EdgeS001G037082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G037082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31617ac63cee9ab2 : q11EdgeS001G037082P04AtanP1 = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanP1_exact : (q11EdgeS001G037082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G037082P04AtanP1 = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_31617ac63cee9ab2
  have hBridge2 : q11EdgeS001G037082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge10 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (513453065194490601049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P04AtanP0 * (q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (513453065194490601049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (513453065194490601049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P04AtanP0 * (q11EdgeS001G037082P04AtanDown ^ 2)) = q11EdgeS001G037082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P04AtanDown ^ 2) 0 q11EdgeS001G037082P04AtanP0 q11EdgeS001G037082P04AtanP1 q11EdgeS001G037082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_287ce785ec388ac7 : q11EdgeS001G037082P04AtanP2 = N3.frac (263634050157617815482429124266401279900401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanP2_exact : (q11EdgeS001G037082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G037082P04AtanP2 = N3.frac (263634050157617815482429124266401279900401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_287ce785ec388ac7
  have hBridge2 : q11EdgeS001G037082P04AtanP1 = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_31617ac63cee9ab2
  have hBridge3 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge10 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (513453065194490601049 : Int) * (513453065194490601049 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (263634050157617815482429124266401279900401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P04AtanP1 * (q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (263634050157617815482429124266401279900401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (263634050157617815482429124266401279900401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (263634050157617815482429124266401279900401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P04AtanP1 * (q11EdgeS001G037082P04AtanDown ^ 2)) = q11EdgeS001G037082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P04AtanDown ^ 2) 1 q11EdgeS001G037082P04AtanP1 q11EdgeS001G037082P04AtanP2 q11EdgeS001G037082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d1098cfd4c637bd0 : q11EdgeS001G037082P04AtanP3 = N3.frac (135363711143066945330194989619057631961898884303116873346120649) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanP3_exact : (q11EdgeS001G037082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G037082P04AtanP3 = N3.frac (135363711143066945330194989619057631961898884303116873346120649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d1098cfd4c637bd0
  have hBridge2 : q11EdgeS001G037082P04AtanP2 = N3.frac (263634050157617815482429124266401279900401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_287ce785ec388ac7
  have hBridge3 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge10 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (263634050157617815482429124266401279900401 : Int) * (513453065194490601049 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (135363711143066945330194989619057631961898884303116873346120649 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P04AtanP2 * (q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (135363711143066945330194989619057631961898884303116873346120649) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135363711143066945330194989619057631961898884303116873346120649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (135363711143066945330194989619057631961898884303116873346120649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P04AtanP2 * (q11EdgeS001G037082P04AtanDown ^ 2)) = q11EdgeS001G037082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P04AtanDown ^ 2) 2 q11EdgeS001G037082P04AtanP2 q11EdgeS001G037082P04AtanP3 q11EdgeS001G037082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1bea4802d988a7a0 : q11EdgeS001G037082P04AtanP4 = N3.frac (69502912402509346120414363494062370841857779750756094748258165290019797836479960801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanP4_exact : (q11EdgeS001G037082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G037082P04AtanP4 = N3.frac (69502912402509346120414363494062370841857779750756094748258165290019797836479960801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1bea4802d988a7a0
  have hBridge2 : q11EdgeS001G037082P04AtanP3 = N3.frac (135363711143066945330194989619057631961898884303116873346120649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d1098cfd4c637bd0
  have hBridge3 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge10 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135363711143066945330194989619057631961898884303116873346120649 : Int) * (513453065194490601049 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (69502912402509346120414363494062370841857779750756094748258165290019797836479960801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P04AtanP3 * (q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (69502912402509346120414363494062370841857779750756094748258165290019797836479960801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69502912402509346120414363494062370841857779750756094748258165290019797836479960801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (69502912402509346120414363494062370841857779750756094748258165290019797836479960801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P04AtanP3 * (q11EdgeS001G037082P04AtanDown ^ 2)) = q11EdgeS001G037082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P04AtanDown ^ 2) 3 q11EdgeS001G037082P04AtanP3 q11EdgeS001G037082P04AtanP4 q11EdgeS001G037082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f2e586816c6a81d9 : q11EdgeS001G037082P04AtanP5 = N3.frac (35686483413012600664492653348849799494811461554847504627424772659226002022898944566679762459630449480249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanP5_exact : (q11EdgeS001G037082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G037082P04AtanP5 = N3.frac (35686483413012600664492653348849799494811461554847504627424772659226002022898944566679762459630449480249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f2e586816c6a81d9
  have hBridge2 : q11EdgeS001G037082P04AtanP4 = N3.frac (69502912402509346120414363494062370841857779750756094748258165290019797836479960801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1bea4802d988a7a0
  have hBridge3 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge10 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69502912402509346120414363494062370841857779750756094748258165290019797836479960801 : Int) * (513453065194490601049 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (35686483413012600664492653348849799494811461554847504627424772659226002022898944566679762459630449480249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P04AtanP4 * (q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (35686483413012600664492653348849799494811461554847504627424772659226002022898944566679762459630449480249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35686483413012600664492653348849799494811461554847504627424772659226002022898944566679762459630449480249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (35686483413012600664492653348849799494811461554847504627424772659226002022898944566679762459630449480249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P04AtanP4 * (q11EdgeS001G037082P04AtanDown ^ 2)) = q11EdgeS001G037082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P04AtanDown ^ 2) 4 q11EdgeS001G037082P04AtanP4 q11EdgeS001G037082P04AtanP5 q11EdgeS001G037082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_36cfeb0059e81000 : q11EdgeS001G037082P04AtanP6 = N3.frac (18323334294423666303126779142997236717708996709035134573289379833333444109878710461589726498530472912039578731020657664181201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanP6_exact : (q11EdgeS001G037082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G037082P04AtanP6 = N3.frac (18323334294423666303126779142997236717708996709035134573289379833333444109878710461589726498530472912039578731020657664181201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_36cfeb0059e81000
  have hBridge2 : q11EdgeS001G037082P04AtanP5 = N3.frac (35686483413012600664492653348849799494811461554847504627424772659226002022898944566679762459630449480249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f2e586816c6a81d9
  have hBridge3 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22659502757 : Int) * (22659502757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513453065194490601049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P04AtanDown ^ 2) = (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanDown) := pow_two q11EdgeS001G037082P04AtanDown
  have hBridge10 : (q11EdgeS001G037082P04AtanDown ^ 2) = N3.frac (513453065194490601049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35686483413012600664492653348849799494811461554847504627424772659226002022898944566679762459630449480249 : Int) * (513453065194490601049 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (18323334294423666303126779142997236717708996709035134573289379833333444109878710461589726498530472912039578731020657664181201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P04AtanP5 * (q11EdgeS001G037082P04AtanDown ^ 2)) = N3.frac (18323334294423666303126779142997236717708996709035134573289379833333444109878710461589726498530472912039578731020657664181201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18323334294423666303126779142997236717708996709035134573289379833333444109878710461589726498530472912039578731020657664181201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (18323334294423666303126779142997236717708996709035134573289379833333444109878710461589726498530472912039578731020657664181201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P04AtanP5 * (q11EdgeS001G037082P04AtanDown ^ 2)) = q11EdgeS001G037082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P04AtanDown ^ 2) 5 q11EdgeS001G037082P04AtanP5 q11EdgeS001G037082P04AtanP6 q11EdgeS001G037082P04AtanP5_exact hBridge19
def q11EdgeS001G037082P04AtanSeries : QI := ⟨((189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843 : Rat) / (45045 * 2 ^ 494)), ((189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G037082P04AtanShifted : QI := ⟨((189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843 : Rat) / (45045 * 2 ^ 494)), ((189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G037082P04AtanPositive : QI := ⟨((65411970358610344215820036324672838548099425624350161501239391495007934088620350342122775893631439684699403041670778181859324662558900182671311720603703537414923071063 : Rat) / (859165191650390625 * 2 ^ 494)), ((65411970358650365466596126893359928524927267474678504247641484395624754964750786057263691403823790339349634654261237534713440922788420260326945204863670625414039228841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G037082P04AtanValue : QI := ⟨((409168823031 : Rat) / 274877906944), ((818337646063 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e5ced578ab3e0641 : q11EdgeS001G037082P04AtanSeries.lo = N3.frac (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f303fed005d39b7a : q11EdgeS001G037082P04AtanSeries.hi = N3.frac (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanSeries_exact : atser q11EdgeS001G037082P04AtanRatio = q11EdgeS001G037082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082P04AtanRatio q11EdgeS001G037082P04AtanDown q11EdgeS001G037082P04AtanUp q11EdgeS001G037082P04AtanH0 q11EdgeS001G037082P04AtanP6 q11EdgeS001G037082P04AtanSeries
    q11EdgeS001G037082P04AtanDown_exact q11EdgeS001G037082P04AtanUp_exact q11EdgeS001G037082P04AtanH0_exact q11EdgeS001G037082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P04AtanDown = N3.frac (22659502757) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G037082P04AtanUp = N3.frac (90638011029) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082P04AtanH0 = N3.frac (8513746749687701268295462632536650021591296986480482666731353359067871143320189491477075788216883952840079856948138973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6a0c80254aaa8e39
  have hBridge7 : q11EdgeS001G037082P04AtanP6 = N3.frac (18323334294423666303126779142997236717708996709035134573289379833333444109878710461589726498530472912039578731020657664181201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_36cfeb0059e81000
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (22659502757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22659502757 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22659502757 : Int) * (8513746749687701268295462632536650021591296986480482666731353359067871143320189491477075788216883952840079856948138973 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (192917267946948255777933432212554699067792103592360288713489813618139637122184575915887226825398430043328847498616520664712648561 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanH0) = N3.frac (192917267946948255777933432212554699067792103592360288713489813618139637122184575915887226825398430043328847498616520664712648561) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22659502757 : Int) * (18323334294423666303126779142997236717708996709035134573289379833333444109878710461589726498530472912039578731020657664181201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (415197643961925716321749249711275982648308641652085558673316720892239377308102050639997150196327207398874652748681153765467104207071157 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanP6) = N3.frac (415197643961925716321749249711275982648308641652085558673316720892239377308102050639997150196327207398874652748681153765467104207071157) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (415197643961925716321749249711275982648308641652085558673316720892239377308102050639997150196327207398874652748681153765467104207071157 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (415197643961925716321749249711275982648308641652085558673316720892239377308102050639997150196327207398874652748681153765467104207071157 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanP6) / (13 : Rat)) = N3.frac (415197643961925716321749249711275982648308641652085558673316720892239377308102050639997150196327207398874652748681153765467104207071157) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((192917267946948255777933432212554699067792103592360288713489813618139637122184575915887226825398430043328847498616520664712648561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (415197643961925716321749249711275982648308641652085558673316720892239377308102050639997150196327207398874652748681153765467104207071157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanH0) - ((q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanP6) / (13 : Rat))) = N3.frac (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((192917267946948255777933432212554699067792103592360288713489813618139637122184575915887226825398430043328847498616520664712648561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (415197643961925716321749249711275982648308641652085558673316720892239377308102050639997150196327207398874652748681153765467104207071157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (189493416344847241664393508452334356605344540490936351747887924239500153130487127812091733950884764072343497163131839802243881408174045777779195814981853 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanH0) + ((q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanP6) / (13 : Rat))) = N3.frac (189493416344847241664393508452334356605344540490936351747887924239500153130487127812091733950884764072343497163131839802243881408174045777779195814981853) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((90638011029 : Int) * 274877906944 - (22659502757 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G037082P04AtanUp - q11EdgeS001G037082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((189493416344847241664393508452334356605344540490936351747887924239500153130487127812091733950884764072343497163131839802243881408174045777779195814981853 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanH0) + ((q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P04AtanUp - q11EdgeS001G037082P04AtanDown)) = N3.frac (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082P04AtanSeries.lo = N3.frac (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5ced578ab3e0641
  have hBridge52 : q11EdgeS001G037082P04AtanSeries.hi = N3.frac (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f303fed005d39b7a
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanH0) - ((q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanP6) / (13 : Rat))) = q11EdgeS001G037082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanH0) + ((q11EdgeS001G037082P04AtanDown * q11EdgeS001G037082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P04AtanUp - q11EdgeS001G037082P04AtanDown)) = q11EdgeS001G037082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6ca1ff28d5cc53f7 : q11EdgeS001G037082P04AtanShifted.lo = N3.frac (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_415f1ced9be2ce83 : q11EdgeS001G037082P04AtanShifted.hi = N3.frac (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanShifted_exact : atanS q11EdgeS001G037082P04AtanReduced = q11EdgeS001G037082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082P04AtanReduced q11EdgeS001G037082P04AtanRatio q11EdgeS001G037082P04AtanIndex q11EdgeS001G037082P04AtanSeries q11EdgeS001G037082P04AtanShifted
    q11EdgeS001G037082P04AtanIndex_exact q11EdgeS001G037082P04AtanRatio_exact q11EdgeS001G037082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P04AtanSeries.lo = N3.frac (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5ced578ab3e0641
  have hBridge5 : q11EdgeS001G037082P04AtanSeries.hi = N3.frac (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f303fed005d39b7a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082P04AtanSeries.lo) = N3.frac (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082P04AtanSeries.hi) = N3.frac (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082P04AtanShifted.lo = N3.frac (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6ca1ff28d5cc53f7
  have hBridge17 : q11EdgeS001G037082P04AtanShifted.hi = N3.frac (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_415f1ced9be2ce83
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082P04AtanSeries.lo) = q11EdgeS001G037082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082P04AtanSeries.hi) = q11EdgeS001G037082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_03be1ac52e7c7509 : q11EdgeS001G037082P04AtanPositive.lo = N3.frac (65411970358610344215820036324672838548099425624350161501239391495007934088620350342122775893631439684699403041670778181859324662558900182671311720603703537414923071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db1dae55d91a6222 : q11EdgeS001G037082P04AtanPositive.hi = N3.frac (65411970358650365466596126893359928524927267474678504247641484395624754964750786057263691403823790339349634654261237534713440922788420260326945204863670625414039228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P04AtanPositive_exact : atanP q11EdgeS001G037082P04AtanMagnitude = q11EdgeS001G037082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082P04AtanMagnitude q11EdgeS001G037082P04AtanReduced q11EdgeS001G037082P04AtanShifted q11EdgeS001G037082P04AtanPositive
    q11EdgeS001G037082P04AtanReduced_exact q11EdgeS001G037082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P04AtanMagnitude = N3.frac (129157171555197625211) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (1 : Int) * 10647044418750000000 < (129157171555197625211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118510127136447625210 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082P04AtanShifted.lo = N3.frac (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6ca1ff28d5cc53f7
  have hBridge24 : q11EdgeS001G037082P04AtanShifted.hi = N3.frac (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_415f1ced9be2ce83
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (189493416346942630485890827644961191224628711002933777353786179729124455595901009203008086556083373728625191871015650860532154047215074010122296434471133 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65411970358610344215820036324672838548099425624350161501239391495007934088620350342122775893631439684699403041670778181859324662558900182671311720603703537414923071063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P04AtanShifted.hi) = N3.frac (65411970358610344215820036324672838548099425624350161501239391495007934088620350342122775893631439684699403041670778181859324662558900182671311720603703537414923071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (189493416344844364344720852307120246883044041348376598969001275286578547045611344593206988803673828892092636615584565600900333047778451090747040811863843 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65411970358650365466596126893359928524927267474678504247641484395624754964750786057263691403823790339349634654261237534713440922788420260326945204863670625414039228841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P04AtanShifted.lo) = N3.frac (65411970358650365466596126893359928524927267474678504247641484395624754964750786057263691403823790339349634654261237534713440922788420260326945204863670625414039228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082P04AtanPositive.lo = N3.frac (65411970358610344215820036324672838548099425624350161501239391495007934088620350342122775893631439684699403041670778181859324662558900182671311720603703537414923071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03be1ac52e7c7509
  have hBridge46 : q11EdgeS001G037082P04AtanPositive.hi = N3.frac (65411970358650365466596126893359928524927267474678504247641484395624754964750786057263691403823790339349634654261237534713440922788420260326945204863670625414039228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db1dae55d91a6222
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65411970358610344215820036324672838548099425624350161501239391495007934088620350342122775893631439684699403041670778181859324662558900182671311720603703537414923071063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65411970358610344215820036324672838548099425624350161501239391495007934088620350342122775893631439684699403041670778181859324662558900182671311720603703537414923071063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P04AtanShifted.hi) = q11EdgeS001G037082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65411970358650365466596126893359928524927267474678504247641484395624754964750786057263691403823790339349634654261237534713440922788420260326945204863670625414039228841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65411970358650365466596126893359928524927267474678504247641484395624754964750786057263691403823790339349634654261237534713440922788420260326945204863670625414039228841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P04AtanShifted.lo) = q11EdgeS001G037082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082P04AtanValue_exact : atanI q11EdgeS001G037082P04AtanArgument = q11EdgeS001G037082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082P04AtanArgument q11EdgeS001G037082P04AtanMagnitude q11EdgeS001G037082P04AtanPositive q11EdgeS001G037082P04AtanValue
    q11EdgeS001G037082P04AtanMagnitude_exact q11EdgeS001G037082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P04AtanArgument = N3.frac (129157171555197625211) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (0 : Int) * 10647044418750000000 ≤ (129157171555197625211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129157171555197625211 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P04AtanPositive.lo = N3.frac (65411970358610344215820036324672838548099425624350161501239391495007934088620350342122775893631439684699403041670778181859324662558900182671311720603703537414923071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03be1ac52e7c7509
  have hBridge10 : q11EdgeS001G037082P04AtanPositive.hi = N3.frac (65411970358650365466596126893359928524927267474678504247641484395624754964750786057263691403823790339349634654261237534713440922788420260326945204863670625414039228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db1dae55d91a6222
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1636675292124 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65411970358610344215820036324672838548099425624350161501239391495007934088620350342122775893631439684699403041670778181859324662558900182671311720603703537414923071063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 441118034265752640447497962666661604381088302244460704023030325571147112145329345718801539200503340464754869872811875080905659671248911869820742811384978296052645888 rfl
  have hInt13 : (65411970358610344215820036324672838548099425624350161501239391495007934088620350342122775893631439684699403041670778181859324662558900182671311720603703537414923071063 : Int) * 1099511627776 < ((1636675292124 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43502370543541706754110016792343705971383162740362922261742821313905374755084777641255944839704182859814746415240863540020798735476732591762004562788615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G037082P04AtanPositive.lo) = N3.frac (1636675292124) 1099511627776 := root129_rdn_cert (1636675292124 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1636675292126 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65411970358650365466596126893359928524927267474678504247641484395624754964750786057263691403823790339349634654261237534713440922788420260326945204863670625414039228841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 501460042909137724633818826210807800228730424644610308631294646488462495629884189221042318551201434934632688952057206888433214942765663364883115306226466087675887615 rfl
  have hInt17 : (65411970358650365466596126893359928524927267474678504247641484395624754964750786057263691403823790339349634654261237534713440922788420260326945204863670625414039228841 : Int) * 1099511627776 ≤ (1636675292126 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43442028534898321669923695928799559775535520617962772657134556992988059371600222797753704060353484765344868596161618208213271180205215840266942190293773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G037082P04AtanPositive.hi) = N3.frac (1636675292126) 1099511627776 := root129_rup_cert (1636675292126 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082P04AtanValue.lo = N3.frac (409168823031) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G037082P04AtanValue.hi = N3.frac (818337646063) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1636675292124 : Int) * 274877906944 = (409168823031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082P04AtanPositive.lo) = q11EdgeS001G037082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1636675292126 : Int) * 549755813888 = (818337646063 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082P04AtanPositive.hi) = q11EdgeS001G037082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082P04 : EV := ⟨⟨((-169684074107 : Rat) / 274877906944), ((-678736295019 : Rat) / 1099511627776)⟩, ⟨((2158525099 : Rat) / 4294967296), ((1105164852397 : Rat) / 2199023255552)⟩, ⟨((409168823031 : Rat) / 274877906944), ((818337646063 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G037082P04AtU_exact : edge q11EdgeS001G037082P04U q11EdgeS001G037082Y = q11EdgeS001G037082P04 := by
  refine q11Edge082_exact q11EdgeS001G037082P04U q11EdgeS001G037082Y q11EdgeS001G037082P04LogArgument q11EdgeS001G037082P04AtanArgument q11EdgeS001G037082P04LogValue q11EdgeS001G037082P04AtanValue q11EdgeS001G037082P04
    q11EdgeS001G037082P04LogArgument_exact q11EdgeS001G037082P04AtanArgument_exact q11EdgeS001G037082P04LogValue_exact q11EdgeS001G037082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P04U = N3.frac (129157171555197625211) (78401692340371445000) := rfl
  have hBridge5 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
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
  have hInt17 : 0 < (78401692340371445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78401692340371444999 rfl
  have hInt18 : (0 : Int) * 78401692340371445000 ≤ (129157171555197625211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129157171555197625211 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082P04LogValue.lo = N3.frac (2158525099) (2147483648) := rfl
  have hBridge25 : q11EdgeS001G037082P04LogValue.hi = N3.frac (1105164852397) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2158525099 : Int) * (4294967296 : Int) = (2158525099 : Int) * 2 * 2147483648 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.lo) = N3.frac (2158525099) (4294967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1105164852397 : Int) * (2199023255552 : Int) = (1105164852397 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.hi) = N3.frac (1105164852397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082P04AtanValue.lo = N3.frac (409168823031) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G037082P04AtanValue.hi = N3.frac (818337646063) (549755813888) := rfl
  have hInt38 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2158525099 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (-2136442197 : Int) * 4294967296 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.lo) - (1 : Rat)) = N3.frac (-2136442197) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (336732704552949056767262720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (129157171555197625211 : Int) * (-2136442197 : Int) * (336732704552949056767262720000 : Int) = (-275936831355692321174971428567 : Int) * 78401692340371445000 * 4294967296 := rfl
  have hBridge47 : (q11EdgeS001G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.lo) - (1 : Rat))) = N3.frac (-275936831355692321174971428567) (336732704552949056767262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6570394235179493790580736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (409168823031 : Int) * (6570394235179493790580736 : Int) = (1328182510237413112265625 : Int) * 15680338468074289 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082P04AtanValue.lo) = N3.frac (1328182510237413112265625) (6570394235179493790580736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (336732704552949056767262720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6570394235179493790580736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (336732704552949056767262720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-275936831355692321174971428567 : Int) * 6570394235179493790580736 + (1328182510237413112265625 : Int) * 336732704552949056767262720000) * (336732704552949056767262720000 : Int) = (-207867477706024899171358147317 : Int) * 336732704552949056767262720000 * 6570394235179493790580736 := rfl
  have hBridge57 : ((q11EdgeS001G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P04AtanValue.lo)) = N3.frac (-207867477706024899171358147317) (336732704552949056767262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1105164852397 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1093858403155 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1093858403155) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34481428946221983412967702528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (129157171555197625211 : Int) * (-1093858403155 : Int) * (34481428946221983412967702528000 : Int) = (-28255931486676972450750525988141 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.hi) - (1 : Rat))) = N3.frac (-28255931486676972450750525988141) (34481428946221983412967702528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (818337646063 : Int) * (538772327284718490827620352 : Int) = (108910965839600963261015625 : Int) * 15680338468074289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082P04AtanValue.hi) = N3.frac (108910965839600963261015625) (538772327284718490827620352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34481428946221983412967702528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34481428946221983412967702528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-28255931486676972450750525988141 : Int) * 538772327284718490827620352 + (108910965839600963261015625 : Int) * 34481428946221983412967702528000) * (34481428946221983412967702528000 : Int) = (-21285629672942510802045525988141 : Int) * 34481428946221983412967702528000 * 538772327284718490827620352 := rfl
  have hBridge77 : ((q11EdgeS001G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P04AtanValue.hi)) = N3.frac (-21285629672942510802045525988141) (34481428946221983412967702528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (336732704552949056767262720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-678736296428 : Int) * 336732704552949056767262720000 ≤ (-207867477706024899171358147317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209748925281558814879287083008 rfl
  have hInt80 : (-207867477706024899171358147317 : Int) * 1099511627776 < ((-678736296428 : Int)+1) * 336732704552949056767262720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126983779271390241887975636991 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P04AtanValue.lo))) = N3.frac (-678736296428) 1099511627776 := root129_rdn_cert (-678736296428 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34481428946221983412967702528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-678736295019 : Int)-1) * 34481428946221983412967702528000 < (-21285629672942510802045525988141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19945292568053447097186028355583 rfl
  have hInt84 : (-21285629672942510802045525988141 : Int) * 1099511627776 ≤ (-678736295019 : Int) * 34481428946221983412967702528000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14536136378168536315781674172416 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P04AtanValue.hi))) = N3.frac (-678736295019) 1099511627776 := root129_rup_cert (-678736295019 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082P04.g.lo = N3.frac (-169684074107) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-678736296428 : Int) * 274877906944 = (-169684074107 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P04AtanValue.lo))) = q11EdgeS001G037082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082P04.g.hi = N3.frac (-678736295019) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-678736295019 : Int) * 1099511627776 = (-678736295019 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P04AtanValue.hi))) = q11EdgeS001G037082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082P04.l.lo = N3.frac (2158525099) (4294967296) := rfl
  have hInt97 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2158525099 : Int) * 4294967296 = (2158525099 : Int) * 4294967296 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.lo) = q11EdgeS001G037082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082P04.l.hi = N3.frac (1105164852397) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1105164852397 : Int) * 2199023255552 = (1105164852397 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P04LogValue.hi) = q11EdgeS001G037082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082P04.a.lo = N3.frac (409168823031) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (409168823031 : Int) * 274877906944 = (409168823031 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G037082P04AtanValue.lo = q11EdgeS001G037082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082P04.a.hi = N3.frac (818337646063) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (818337646063 : Int) * 549755813888 = (818337646063 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G037082P04AtanValue.hi = q11EdgeS001G037082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082P04_exact : edge (q11EdgeS001G037082X - pinnedEdge 4) q11EdgeS001G037082Y = q11EdgeS001G037082P04 := by
  rw [q11EdgeS001G037082P04U_exact]
  exact q11EdgeS001G037082P04AtU_exact

end Li2Lean.P0.Q11Data
end
