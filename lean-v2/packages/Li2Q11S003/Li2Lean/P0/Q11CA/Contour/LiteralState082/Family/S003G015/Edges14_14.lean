/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G015.Coordinates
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
def q11EdgeS003G015082E0U : Rat := ((12020862171456346721881 : Rat) / 5074153319198756845000)
def q11EdgeS003G015082E0LogArgument : Rat := ((146445464451201199187369094057873534764178161 : Rat) / 25747031906735761170500941393434354025000000)
def q11EdgeS003G015082E0AtanArgument : Rat := ((12020862171456346721881 : Rat) / 1394394888850000000000)
theorem q11EdgeS003G015082E0U_exact : q11EdgeS003G015082X = q11EdgeS003G015082E0U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082E0U = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12020862171456346721881 : Int) * 5074153319198756845000 = (12020862171456346721881 : Int) * 5074153319198756845000 := rfl
  have hBridge6 : q11EdgeS003G015082X = q11EdgeS003G015082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G015082E0LogArgument_exact : q11EdgeS003G015082E0U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082E0LogArgument := by
  have hBridge1 : q11EdgeS003G015082E0U = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hInt2 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12020862171456346721881 : Int) * (12020862171456346721881 : Int) * (25747031906735761170500941393434354025000000 : Int) = (144501127345150195333046594057873534764178161 : Int) * 5074153319198756845000 * 5074153319198756845000 := rfl
  have hBridge6 : (q11EdgeS003G015082E0U * q11EdgeS003G015082E0U) = N3.frac (144501127345150195333046594057873534764178161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0U ^ 2) = (q11EdgeS003G015082E0U * q11EdgeS003G015082E0U) := pow_two q11EdgeS003G015082E0U
  have hBridge8 : (q11EdgeS003G015082E0U ^ 2) = N3.frac (144501127345150195333046594057873534764178161) (25747031906735761170500941393434354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt10 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278878977770000000 : Int) * (278878977770000000 : Int) * (1029881276269430446820037655737374161 : Int) = (77773484242040154172900000000000000 : Int) * 1014830663839751369 * 1014830663839751369 := rfl
  have hBridge14 : (q11EdgeS003G015082Y * q11EdgeS003G015082Y) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G015082Y ^ 2) = (q11EdgeS003G015082Y * q11EdgeS003G015082Y) := pow_two q11EdgeS003G015082Y
  have hBridge16 : (q11EdgeS003G015082Y ^ 2) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := hBridge15.trans hBridge14
  have hInt17 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144501127345150195333046594057873534764178161 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 25747031906735761170500941393434354025000000) * (25747031906735761170500941393434354025000000 : Int) = (146445464451201199187369094057873534764178161 : Int) * 25747031906735761170500941393434354025000000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082E0U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (146445464451201199187369094057873534764178161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082E0LogArgument = N3.frac (146445464451201199187369094057873534764178161) (25747031906735761170500941393434354025000000) := rfl
  have hInt23 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146445464451201199187369094057873534764178161 : Int) * 25747031906735761170500941393434354025000000 = (146445464451201199187369094057873534764178161 : Int) * 25747031906735761170500941393434354025000000 := rfl
  have hBridge26 : ((q11EdgeS003G015082E0U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082E0AtanArgument_exact : q11EdgeS003G015082E0U / q11EdgeS003G015082Y = q11EdgeS003G015082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G015082E0U = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12020862171456346721881 : Int) * 1014830663839751369 * (1394394888850000000000 : Int) = (12020862171456346721881 : Int) * 5074153319198756845000 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082E0U / q11EdgeS003G015082Y) = N3.frac (12020862171456346721881) (1394394888850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082E0AtanArgument = N3.frac (12020862171456346721881) (1394394888850000000000) := rfl
  have hInt10 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12020862171456346721881 : Int) * 1394394888850000000000 = (12020862171456346721881 : Int) * 1394394888850000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082E0U / q11EdgeS003G015082Y) = q11EdgeS003G015082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082E0LogK : Int := 3
def q11EdgeS003G015082E0LogDown : Rat := ((781733267267 : Rat) / 1099511627776)
def q11EdgeS003G015082E0LogUp : Rat := ((195433316817 : Rat) / 274877906944)
def q11EdgeS003G015082E0LogY : Rat := ((-317778360509 : Rat) / 1881244895043)
theorem q11EdgeS003G015082E0LogK_exact : logRed q11EdgeS003G015082E0LogArgument = q11EdgeS003G015082E0LogK := by
  have hBridge1 : q11EdgeS003G015082E0LogArgument = N3.frac (146445464451201199187369094057873534764178161) (25747031906735761170500941393434354025000000) := rfl
  have hInt2 : (25747031906735761170500941393434354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-21467611720866890787753707634778556928559 : Int) * 146445464451201199187369094057873534764178161 + (122104729605665115883960310853101304877281 : Int) * 25747031906735761170500941393434354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082E0LogArgument.num = (146445464451201199187369094057873534764178161 : Int) ∧ q11EdgeS003G015082E0LogArgument.den = (25747031906735761170500941393434354025000000 : Nat) := N3.canonical hInt2 (-21467611720866890787753707634778556928559) (122104729605665115883960310853101304877281) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 146445464451201199187369094057873534764178161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (146445464451201199187369094057873534764178161 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 146445464451201199187369094057873534764178161 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25747031906735761170500941393434354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25747031906735761170500941393434354025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25747031906735761170500941393434354025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102988127626943044682003765573737416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146445464451201199187369094057873534764178161 : Int) * 1 * (102988127626943044682003765573737416100000000 : Int) = (146445464451201199187369094057873534764178161 : Int) * 25747031906735761170500941393434354025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082E0LogArgument / pow2z (2 : Int)) = N3.frac (146445464451201199187369094057873534764178161) (102988127626943044682003765573737416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (102988127626943044682003765573737416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102988127626943044682003765573737416099999999 rfl
  have hInt41 : (4 : Int) * 102988127626943044682003765573737416100000000 < (146445464451201199187369094057873534764178161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27383882845831418834092219878670939892534482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G015082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G015082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 146445464451201199187369094057873534764178161 : Int) - (Nat.log2 25747031906735761170500941393434354025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G015082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G015082E0LogDown_exact : rdn (q11EdgeS003G015082E0LogArgument / pow2z q11EdgeS003G015082E0LogK) = q11EdgeS003G015082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G015082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G015082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E0LogArgument = N3.frac (146445464451201199187369094057873534764178161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205976255253886089364007531147474832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146445464451201199187369094057873534764178161 : Int) * 1 * (205976255253886089364007531147474832200000000 : Int) = (146445464451201199187369094057873534764178161 : Int) * 25747031906735761170500941393434354025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E0LogArgument / pow2z q11EdgeS003G015082E0LogK) = N3.frac (146445464451201199187369094057873534764178161) (205976255253886089364007531147474832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205976255253886089364007531147474832200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (781733267267 : Int) * 205976255253886089364007531147474832200000000 ≤ (146445464451201199187369094057873534764178161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110625799820255629777209165353876498580199936 rfl
  have hInt18 : (146445464451201199187369094057873534764178161 : Int) * 1099511627776 < ((781733267267 : Int)+1) * 205976255253886089364007531147474832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95350455433630459586798365793598333619800063 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082E0LogArgument / pow2z q11EdgeS003G015082E0LogK)) = N3.frac (781733267267) 1099511627776 := root129_rdn_cert (781733267267 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082E0LogDown = N3.frac (781733267267) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (781733267267 : Int) * 1099511627776 = (781733267267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082E0LogArgument / pow2z q11EdgeS003G015082E0LogK)) = q11EdgeS003G015082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082E0LogUp_exact : rup (q11EdgeS003G015082E0LogArgument / pow2z q11EdgeS003G015082E0LogK) = q11EdgeS003G015082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G015082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G015082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E0LogArgument = N3.frac (146445464451201199187369094057873534764178161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205976255253886089364007531147474832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146445464451201199187369094057873534764178161 : Int) * 1 * (205976255253886089364007531147474832200000000 : Int) = (146445464451201199187369094057873534764178161 : Int) * 25747031906735761170500941393434354025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E0LogArgument / pow2z q11EdgeS003G015082E0LogK) = N3.frac (146445464451201199187369094057873534764178161) (205976255253886089364007531147474832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205976255253886089364007531147474832200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((781733267268 : Int)-1) * 205976255253886089364007531147474832200000000 < (146445464451201199187369094057873534764178161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110625799820255629777209165353876498580199935 rfl
  have hInt18 : (146445464451201199187369094057873534764178161 : Int) * 1099511627776 ≤ (781733267268 : Int) * 205976255253886089364007531147474832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95350455433630459586798365793598333619800064 rfl
  have hBridge19 : (rup (q11EdgeS003G015082E0LogArgument / pow2z q11EdgeS003G015082E0LogK)) = N3.frac (781733267268) 1099511627776 := root129_rup_cert (781733267268 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082E0LogUp = N3.frac (195433316817) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (781733267268 : Int) * 274877906944 = (195433316817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082E0LogArgument / pow2z q11EdgeS003G015082E0LogK)) = q11EdgeS003G015082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082E0LogY_exact : logCoordinate q11EdgeS003G015082E0LogDown = q11EdgeS003G015082E0LogY := by
  have hBridge1 : q11EdgeS003G015082E0LogDown = N3.frac (781733267267) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((781733267267 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-317778360509 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082E0LogDown - (1 : Rat)) = N3.frac (-317778360509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((781733267267 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1881244895043 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082E0LogDown + (1 : Rat)) = N3.frac (1881244895043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-317778360509 : Int) * 1099511627776 * (1881244895043 : Int) = (-317778360509 : Int) * 1099511627776 * (1881244895043 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082E0LogDown - (1 : Rat)) / (q11EdgeS003G015082E0LogDown + (1 : Rat))) = N3.frac (-317778360509) (1881244895043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082E0LogDown = ((q11EdgeS003G015082E0LogDown - (1 : Rat)) / (q11EdgeS003G015082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082E0LogDown = N3.frac (-317778360509) (1881244895043) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt23 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-317778360509 : Int) * 1881244895043 = (-317778360509 : Int) * 1881244895043 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082E0LogDown = q11EdgeS003G015082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082E0LogH0 : Rat := ((7993426216328514940748672010853886297352742119873722560837551449964760789587879580999211467511118154379606616555233736480644 : Rat) / 7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995)
def q11EdgeS003G015082E0LogH1 : Rat := ((758687654190617388182950131804337424677572709426425052519632262261357101263131011714700010833305329 : Rat) / 2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755)
def q11EdgeS003G015082E0LogH2 : Rat := ((129050111686803955019701228316373025377614461655904419007450675649638753824 : Rat) / 632075521948234819082941975414270940276961259210632771446753244416707411995)
def q11EdgeS003G015082E0LogH3 : Rat := ((5218710164029558504060139710879069442276771000485 : Rat) / 35719740798506951578436773469212255396327302846951)
def q11EdgeS003G015082E0LogH4 : Rat := ((491836465235171860275828 : Rat) / 4325545100708758771743371)
def q11EdgeS003G015082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082E0LogP1 : Rat := ((100983086407787970739081 : Rat) / 3539082355125348085971849)
def q11EdgeS003G015082E0LogP2 : Rat := ((10197583740442771604111229447429581857380724561 : Rat) / 12525103916359580423607699787905596048062820478801)
def q11EdgeS003G015082E0LogP3 : Rat := ((1029783480011786062933327358939859934157579917891593220594134459268441 : Rat) / 44327374266499584714907619055026793214228451944641778776785292465587273049)
def q11EdgeS003G015082E0LogP4 : Rat := ((103990714143342788621432827822441408785362582807403491699172253982949368710984730745348642721 : Rat) / 156878228115606099399820777003539393822765022040350421226964391963086209689449253169452786890397601)
def q11EdgeS003G015082E0LogP5 : Rat := ((10501303271944763447059578481065916419523523593183140442440331767569902814734346534950568515803632747454886580879401 : Rat) / 555204969027270832141228134345626897061765810362047455046168211744498069470526245999352461479334123211534320660590103134249)
def q11EdgeS003G015082E0LogP6 : Rat := ((1060454015705184585806100622616064500527349878305286711618154092774076865915045928317851871160992561651930538656006066830242777688898570481 : Rat) / 1964916109362329596026815463821621149938664205401445935156485474750563115063914502490703771042447796542032536482755643205638154473899441204081756401)
theorem q11EdgeS003G015082E0LogH6_exact : hsum (q11EdgeS003G015082E0LogY ^ 2) 6 0 = q11EdgeS003G015082E0LogH6 := by
  have hBridge1 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt2 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge6 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge8 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082E0LogH5_exact : hsum (q11EdgeS003G015082E0LogY ^ 2) 5 1 = q11EdgeS003G015082E0LogH5 := by
  have hBridge1 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt2 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge6 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge8 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100983086407787970739081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3539082355125348085971849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH6)) = q11EdgeS003G015082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082E0LogY ^ 2) 5 0 q11EdgeS003G015082E0LogH6 q11EdgeS003G015082E0LogH5 q11EdgeS003G015082E0LogH6_exact hBridge32
theorem q11EdgeS003G015082E0LogH4_exact : hsum (q11EdgeS003G015082E0LogY ^ 2) 4 2 = q11EdgeS003G015082E0LogH4 := by
  have hBridge1 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt2 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge6 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge8 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E0LogH4 = N3.frac (491836465235171860275828) (4325545100708758771743371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38929905906378828945690339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100983086407787970739081 : Int) * (1 : Int) * (38929905906378828945690339 : Int) = (100983086407787970739081 : Int) * 3539082355125348085971849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH5) = N3.frac (100983086407787970739081) (38929905906378828945690339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38929905906378828945690339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4325545100708758771743371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38929905906378828945690339 + (100983086407787970739081 : Int) * 9) * (4325545100708758771743371 : Int) = (491836465235171860275828 : Int) * 9 * 38929905906378828945690339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH5)) = N3.frac (491836465235171860275828) (4325545100708758771743371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4325545100708758771743371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4325545100708758771743371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (491836465235171860275828 : Int) * 4325545100708758771743371 = (491836465235171860275828 : Int) * 4325545100708758771743371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH5)) = q11EdgeS003G015082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082E0LogY ^ 2) 4 1 q11EdgeS003G015082E0LogH5 q11EdgeS003G015082E0LogH4 q11EdgeS003G015082E0LogH5_exact hBridge32
theorem q11EdgeS003G015082E0LogH3_exact : hsum (q11EdgeS003G015082E0LogY ^ 2) 3 3 = q11EdgeS003G015082E0LogH3 := by
  have hBridge1 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt2 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge6 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge8 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E0LogH3 = N3.frac (5218710164029558504060139710879069442276771000485) (35719740798506951578436773469212255396327302846951) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082E0LogH4 = N3.frac (491836465235171860275828) (4325545100708758771743371) := rfl
  have hInt19 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4325545100708758771743371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5102820114072421654062396209887465056618186120993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100983086407787970739081 : Int) * (491836465235171860275828 : Int) * (5102820114072421654062396209887465056618186120993 : Int) = (16555721422448121428249071570229197951226411356 : Int) * 3539082355125348085971849 * 4325545100708758771743371 := rfl
  have hBridge23 : ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH4) = N3.frac (16555721422448121428249071570229197951226411356) (5102820114072421654062396209887465056618186120993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5102820114072421654062396209887465056618186120993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35719740798506951578436773469212255396327302846951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5102820114072421654062396209887465056618186120993 + (16555721422448121428249071570229197951226411356 : Int) * 7) * (35719740798506951578436773469212255396327302846951 : Int) = (5218710164029558504060139710879069442276771000485 : Int) * 7 * 5102820114072421654062396209887465056618186120993 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH4)) = N3.frac (5218710164029558504060139710879069442276771000485) (35719740798506951578436773469212255396327302846951) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35719740798506951578436773469212255396327302846951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35719740798506951578436773469212255396327302846951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5218710164029558504060139710879069442276771000485 : Int) * 35719740798506951578436773469212255396327302846951 = (5218710164029558504060139710879069442276771000485 : Int) * 35719740798506951578436773469212255396327302846951 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH4)) = q11EdgeS003G015082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082E0LogY ^ 2) 3 2 q11EdgeS003G015082E0LogH4 q11EdgeS003G015082E0LogH3 q11EdgeS003G015082E0LogH4_exact hBridge32
theorem q11EdgeS003G015082E0LogH2_exact : hsum (q11EdgeS003G015082E0LogY ^ 2) 2 4 = q11EdgeS003G015082E0LogH2 := by
  have hBridge1 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt2 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge6 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge8 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E0LogH2 = N3.frac (129050111686803955019701228316373025377614461655904419007450675649638753824) (632075521948234819082941975414270940276961259210632771446753244416707411995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082E0LogH3 = N3.frac (5218710164029558504060139710879069442276771000485) (35719740798506951578436773469212255396327302846951) := rfl
  have hInt19 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35719740798506951578436773469212255396327302846951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126415104389646963816588395082854188055392251842126554289350648883341482399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100983086407787970739081 : Int) * (5218710164029558504060139710879069442276771000485 : Int) * (126415104389646963816588395082854188055392251842126554289350648883341482399 : Int) = (527001459431398240622566646703767464444441962755572943620005353259454285 : Int) * 3539082355125348085971849 * 35719740798506951578436773469212255396327302846951 := rfl
  have hBridge23 : ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH3) = N3.frac (527001459431398240622566646703767464444441962755572943620005353259454285) (126415104389646963816588395082854188055392251842126554289350648883341482399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126415104389646963816588395082854188055392251842126554289350648883341482399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (632075521948234819082941975414270940276961259210632771446753244416707411995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126415104389646963816588395082854188055392251842126554289350648883341482399 + (527001459431398240622566646703767464444441962755572943620005353259454285 : Int) * 5) * (632075521948234819082941975414270940276961259210632771446753244416707411995 : Int) = (129050111686803955019701228316373025377614461655904419007450675649638753824 : Int) * 5 * 126415104389646963816588395082854188055392251842126554289350648883341482399 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH3)) = N3.frac (129050111686803955019701228316373025377614461655904419007450675649638753824) (632075521948234819082941975414270940276961259210632771446753244416707411995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (632075521948234819082941975414270940276961259210632771446753244416707411995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (632075521948234819082941975414270940276961259210632771446753244416707411995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129050111686803955019701228316373025377614461655904419007450675649638753824 : Int) * 632075521948234819082941975414270940276961259210632771446753244416707411995 = (129050111686803955019701228316373025377614461655904419007450675649638753824 : Int) * 632075521948234819082941975414270940276961259210632771446753244416707411995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH3)) = q11EdgeS003G015082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082E0LogY ^ 2) 2 3 q11EdgeS003G015082E0LogH3 q11EdgeS003G015082E0LogH2 q11EdgeS003G015082E0LogH3_exact hBridge32
theorem q11EdgeS003G015082E0LogH1_exact : hsum (q11EdgeS003G015082E0LogY ^ 2) 1 5 = q11EdgeS003G015082E0LogH1 := by
  have hBridge1 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt2 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge6 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge8 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E0LogH1 = N3.frac (758687654190617388182950131804337424677572709426425052519632262261357101263131011714700010833305329) (2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082E0LogH2 = N3.frac (129050111686803955019701228316373025377614461655904419007450675649638753824) (632075521948234819082941975414270940276961259210632771446753244416707411995) := rfl
  have hInt19 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (632075521948234819082941975414270940276961259210632771446753244416707411995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100983086407787970739081 : Int) * (129050111686803955019701228316373025377614461655904419007450675649638753824 : Int) * (2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 : Int) = (13031878579403212023308167034427960211343900963031075082826201696070795949082092329029357094995744 : Int) * 3539082355125348085971849 * 632075521948234819082941975414270940276961259210632771446753244416707411995 := rfl
  have hBridge23 : ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH2) = N3.frac (13031878579403212023308167034427960211343900963031075082826201696070795949082092329029357094995744) (2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 + (13031878579403212023308167034427960211343900963031075082826201696070795949082092329029357094995744 : Int) * 3) * (2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 : Int) = (758687654190617388182950131804337424677572709426425052519632262261357101263131011714700010833305329 : Int) * 3 * 2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH2)) = N3.frac (758687654190617388182950131804337424677572709426425052519632262261357101263131011714700010833305329) (2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (758687654190617388182950131804337424677572709426425052519632262261357101263131011714700010833305329 : Int) * 2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 = (758687654190617388182950131804337424677572709426425052519632262261357101263131011714700010833305329 : Int) * 2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH2)) = q11EdgeS003G015082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082E0LogY ^ 2) 1 4 q11EdgeS003G015082E0LogH2 q11EdgeS003G015082E0LogH1 q11EdgeS003G015082E0LogH2_exact hBridge32
theorem q11EdgeS003G015082E0LogH0_exact : hsum (q11EdgeS003G015082E0LogY ^ 2) 0 6 = q11EdgeS003G015082E0LogH0 := by
  have hBridge1 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt2 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge6 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge8 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082E0LogH0 = N3.frac (7993426216328514940748672010853886297352742119873722560837551449964760789587879580999211467511118154379606616555233736480644) (7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082E0LogH1 = N3.frac (758687654190617388182950131804337424677572709426425052519632262261357101263131011714700010833305329) (2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755) := rfl
  have hInt19 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100983086407787970739081 : Int) * (758687654190617388182950131804337424677572709426425052519632262261357101263131011714700010833305329 : Int) * (7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 : Int) = (76614620939653075031159724814391654064600009155638479623671393608029058248894221378815257528020471548469081209782265862649 : Int) * 3539082355125348085971849 * 2236967326833642528478925894309728393398686425390181932310418181695858915942146758157011961214928755 := rfl
  have hBridge23 : ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH1) = N3.frac (76614620939653075031159724814391654064600009155638479623671393608029058248894221378815257528020471548469081209782265862649) (7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 + (76614620939653075031159724814391654064600009155638479623671393608029058248894221378815257528020471548469081209782265862649 : Int) * 1) * (7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 : Int) = (7993426216328514940748672010853886297352742119873722560837551449964760789587879580999211467511118154379606616555233736480644 : Int) * 1 * 7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH1)) = N3.frac (7993426216328514940748672010853886297352742119873722560837551449964760789587879580999211467511118154379606616555233736480644) (7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7993426216328514940748672010853886297352742119873722560837551449964760789587879580999211467511118154379606616555233736480644 : Int) * 7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 = (7993426216328514940748672010853886297352742119873722560837551449964760789587879580999211467511118154379606616555233736480644 : Int) * 7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082E0LogY ^ 2) * q11EdgeS003G015082E0LogH1)) = q11EdgeS003G015082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082E0LogY ^ 2) 0 5 q11EdgeS003G015082E0LogH1 q11EdgeS003G015082E0LogH0 q11EdgeS003G015082E0LogH1_exact hBridge32
theorem q11EdgeS003G015082E0LogP0_exact : (q11EdgeS003G015082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082E0LogP0 := by
  have hBridge1 : q11EdgeS003G015082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082E0LogP1_exact : (q11EdgeS003G015082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082E0LogP1 := by
  have hBridge1 : q11EdgeS003G015082E0LogP1 = N3.frac (100983086407787970739081) (3539082355125348085971849) := rfl
  have hBridge2 : q11EdgeS003G015082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt4 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge8 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge10 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (100983086407787970739081 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1 * 3539082355125348085971849 := rfl
  have hBridge15 : (q11EdgeS003G015082E0LogP0 * (q11EdgeS003G015082E0LogY ^ 2)) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100983086407787970739081 : Int) * 3539082355125348085971849 = (100983086407787970739081 : Int) * 3539082355125348085971849 := rfl
  have hBridge19 : (q11EdgeS003G015082E0LogP0 * (q11EdgeS003G015082E0LogY ^ 2)) = q11EdgeS003G015082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E0LogY ^ 2) 0 q11EdgeS003G015082E0LogP0 q11EdgeS003G015082E0LogP1 q11EdgeS003G015082E0LogP0_exact hBridge19
theorem q11EdgeS003G015082E0LogP2_exact : (q11EdgeS003G015082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082E0LogP2 := by
  have hBridge1 : q11EdgeS003G015082E0LogP2 = N3.frac (10197583740442771604111229447429581857380724561) (12525103916359580423607699787905596048062820478801) := rfl
  have hBridge2 : q11EdgeS003G015082E0LogP1 = N3.frac (100983086407787970739081) (3539082355125348085971849) := rfl
  have hBridge3 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt4 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge8 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge10 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge9.trans hBridge8
  have hInt11 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12525103916359580423607699787905596048062820478801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100983086407787970739081 : Int) * (100983086407787970739081 : Int) * (12525103916359580423607699787905596048062820478801 : Int) = (10197583740442771604111229447429581857380724561 : Int) * 3539082355125348085971849 * 3539082355125348085971849 := rfl
  have hBridge15 : (q11EdgeS003G015082E0LogP1 * (q11EdgeS003G015082E0LogY ^ 2)) = N3.frac (10197583740442771604111229447429581857380724561) (12525103916359580423607699787905596048062820478801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12525103916359580423607699787905596048062820478801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12525103916359580423607699787905596048062820478801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10197583740442771604111229447429581857380724561 : Int) * 12525103916359580423607699787905596048062820478801 = (10197583740442771604111229447429581857380724561 : Int) * 12525103916359580423607699787905596048062820478801 := rfl
  have hBridge19 : (q11EdgeS003G015082E0LogP1 * (q11EdgeS003G015082E0LogY ^ 2)) = q11EdgeS003G015082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E0LogY ^ 2) 1 q11EdgeS003G015082E0LogP1 q11EdgeS003G015082E0LogP2 q11EdgeS003G015082E0LogP1_exact hBridge19
theorem q11EdgeS003G015082E0LogP3_exact : (q11EdgeS003G015082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082E0LogP3 := by
  have hBridge1 : q11EdgeS003G015082E0LogP3 = N3.frac (1029783480011786062933327358939859934157579917891593220594134459268441) (44327374266499584714907619055026793214228451944641778776785292465587273049) := rfl
  have hBridge2 : q11EdgeS003G015082E0LogP2 = N3.frac (10197583740442771604111229447429581857380724561) (12525103916359580423607699787905596048062820478801) := rfl
  have hBridge3 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt4 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge8 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge10 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge9.trans hBridge8
  have hInt11 : (12525103916359580423607699787905596048062820478801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44327374266499584714907619055026793214228451944641778776785292465587273049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10197583740442771604111229447429581857380724561 : Int) * (100983086407787970739081 : Int) * (44327374266499584714907619055026793214228451944641778776785292465587273049 : Int) = (1029783480011786062933327358939859934157579917891593220594134459268441 : Int) * 12525103916359580423607699787905596048062820478801 * 3539082355125348085971849 := rfl
  have hBridge15 : (q11EdgeS003G015082E0LogP2 * (q11EdgeS003G015082E0LogY ^ 2)) = N3.frac (1029783480011786062933327358939859934157579917891593220594134459268441) (44327374266499584714907619055026793214228451944641778776785292465587273049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44327374266499584714907619055026793214228451944641778776785292465587273049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44327374266499584714907619055026793214228451944641778776785292465587273049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029783480011786062933327358939859934157579917891593220594134459268441 : Int) * 44327374266499584714907619055026793214228451944641778776785292465587273049 = (1029783480011786062933327358939859934157579917891593220594134459268441 : Int) * 44327374266499584714907619055026793214228451944641778776785292465587273049 := rfl
  have hBridge19 : (q11EdgeS003G015082E0LogP2 * (q11EdgeS003G015082E0LogY ^ 2)) = q11EdgeS003G015082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E0LogY ^ 2) 2 q11EdgeS003G015082E0LogP2 q11EdgeS003G015082E0LogP3 q11EdgeS003G015082E0LogP2_exact hBridge19
theorem q11EdgeS003G015082E0LogP4_exact : (q11EdgeS003G015082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082E0LogP4 := by
  have hBridge1 : q11EdgeS003G015082E0LogP4 = N3.frac (103990714143342788621432827822441408785362582807403491699172253982949368710984730745348642721) (156878228115606099399820777003539393822765022040350421226964391963086209689449253169452786890397601) := rfl
  have hBridge2 : q11EdgeS003G015082E0LogP3 = N3.frac (1029783480011786062933327358939859934157579917891593220594134459268441) (44327374266499584714907619055026793214228451944641778776785292465587273049) := rfl
  have hBridge3 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt4 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge8 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge10 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge9.trans hBridge8
  have hInt11 : (44327374266499584714907619055026793214228451944641778776785292465587273049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (156878228115606099399820777003539393822765022040350421226964391963086209689449253169452786890397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1029783480011786062933327358939859934157579917891593220594134459268441 : Int) * (100983086407787970739081 : Int) * (156878228115606099399820777003539393822765022040350421226964391963086209689449253169452786890397601 : Int) = (103990714143342788621432827822441408785362582807403491699172253982949368710984730745348642721 : Int) * 44327374266499584714907619055026793214228451944641778776785292465587273049 * 3539082355125348085971849 := rfl
  have hBridge15 : (q11EdgeS003G015082E0LogP3 * (q11EdgeS003G015082E0LogY ^ 2)) = N3.frac (103990714143342788621432827822441408785362582807403491699172253982949368710984730745348642721) (156878228115606099399820777003539393822765022040350421226964391963086209689449253169452786890397601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (156878228115606099399820777003539393822765022040350421226964391963086209689449253169452786890397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (156878228115606099399820777003539393822765022040350421226964391963086209689449253169452786890397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103990714143342788621432827822441408785362582807403491699172253982949368710984730745348642721 : Int) * 156878228115606099399820777003539393822765022040350421226964391963086209689449253169452786890397601 = (103990714143342788621432827822441408785362582807403491699172253982949368710984730745348642721 : Int) * 156878228115606099399820777003539393822765022040350421226964391963086209689449253169452786890397601 := rfl
  have hBridge19 : (q11EdgeS003G015082E0LogP3 * (q11EdgeS003G015082E0LogY ^ 2)) = q11EdgeS003G015082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E0LogY ^ 2) 3 q11EdgeS003G015082E0LogP3 q11EdgeS003G015082E0LogP4 q11EdgeS003G015082E0LogP3_exact hBridge19
theorem q11EdgeS003G015082E0LogP5_exact : (q11EdgeS003G015082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082E0LogP5 := by
  have hBridge1 : q11EdgeS003G015082E0LogP5 = N3.frac (10501303271944763447059578481065916419523523593183140442440331767569902814734346534950568515803632747454886580879401) (555204969027270832141228134345626897061765810362047455046168211744498069470526245999352461479334123211534320660590103134249) := rfl
  have hBridge2 : q11EdgeS003G015082E0LogP4 = N3.frac (103990714143342788621432827822441408785362582807403491699172253982949368710984730745348642721) (156878228115606099399820777003539393822765022040350421226964391963086209689449253169452786890397601) := rfl
  have hBridge3 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt4 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge8 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge10 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge9.trans hBridge8
  have hInt11 : (156878228115606099399820777003539393822765022040350421226964391963086209689449253169452786890397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (555204969027270832141228134345626897061765810362047455046168211744498069470526245999352461479334123211534320660590103134249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103990714143342788621432827822441408785362582807403491699172253982949368710984730745348642721 : Int) * (100983086407787970739081 : Int) * (555204969027270832141228134345626897061765810362047455046168211744498069470526245999352461479334123211534320660590103134249 : Int) = (10501303271944763447059578481065916419523523593183140442440331767569902814734346534950568515803632747454886580879401 : Int) * 156878228115606099399820777003539393822765022040350421226964391963086209689449253169452786890397601 * 3539082355125348085971849 := rfl
  have hBridge15 : (q11EdgeS003G015082E0LogP4 * (q11EdgeS003G015082E0LogY ^ 2)) = N3.frac (10501303271944763447059578481065916419523523593183140442440331767569902814734346534950568515803632747454886580879401) (555204969027270832141228134345626897061765810362047455046168211744498069470526245999352461479334123211534320660590103134249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (555204969027270832141228134345626897061765810362047455046168211744498069470526245999352461479334123211534320660590103134249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (555204969027270832141228134345626897061765810362047455046168211744498069470526245999352461479334123211534320660590103134249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10501303271944763447059578481065916419523523593183140442440331767569902814734346534950568515803632747454886580879401 : Int) * 555204969027270832141228134345626897061765810362047455046168211744498069470526245999352461479334123211534320660590103134249 = (10501303271944763447059578481065916419523523593183140442440331767569902814734346534950568515803632747454886580879401 : Int) * 555204969027270832141228134345626897061765810362047455046168211744498069470526245999352461479334123211534320660590103134249 := rfl
  have hBridge19 : (q11EdgeS003G015082E0LogP4 * (q11EdgeS003G015082E0LogY ^ 2)) = q11EdgeS003G015082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E0LogY ^ 2) 4 q11EdgeS003G015082E0LogP4 q11EdgeS003G015082E0LogP5 q11EdgeS003G015082E0LogP4_exact hBridge19
theorem q11EdgeS003G015082E0LogP6_exact : (q11EdgeS003G015082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082E0LogP6 := by
  have hBridge1 : q11EdgeS003G015082E0LogP6 = N3.frac (1060454015705184585806100622616064500527349878305286711618154092774076865915045928317851871160992561651930538656006066830242777688898570481) (1964916109362329596026815463821621149938664205401445935156485474750563115063914502490703771042447796542032536482755643205638154473899441204081756401) := rfl
  have hBridge2 : q11EdgeS003G015082E0LogP5 = N3.frac (10501303271944763447059578481065916419523523593183140442440331767569902814734346534950568515803632747454886580879401) (555204969027270832141228134345626897061765810362047455046168211744498069470526245999352461479334123211534320660590103134249) := rfl
  have hBridge3 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hInt4 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge8 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge10 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge9.trans hBridge8
  have hInt11 : (555204969027270832141228134345626897061765810362047455046168211744498069470526245999352461479334123211534320660590103134249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1964916109362329596026815463821621149938664205401445935156485474750563115063914502490703771042447796542032536482755643205638154473899441204081756401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10501303271944763447059578481065916419523523593183140442440331767569902814734346534950568515803632747454886580879401 : Int) * (100983086407787970739081 : Int) * (1964916109362329596026815463821621149938664205401445935156485474750563115063914502490703771042447796542032536482755643205638154473899441204081756401 : Int) = (1060454015705184585806100622616064500527349878305286711618154092774076865915045928317851871160992561651930538656006066830242777688898570481 : Int) * 555204969027270832141228134345626897061765810362047455046168211744498069470526245999352461479334123211534320660590103134249 * 3539082355125348085971849 := rfl
  have hBridge15 : (q11EdgeS003G015082E0LogP5 * (q11EdgeS003G015082E0LogY ^ 2)) = N3.frac (1060454015705184585806100622616064500527349878305286711618154092774076865915045928317851871160992561651930538656006066830242777688898570481) (1964916109362329596026815463821621149938664205401445935156485474750563115063914502490703771042447796542032536482755643205638154473899441204081756401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1964916109362329596026815463821621149938664205401445935156485474750563115063914502490703771042447796542032536482755643205638154473899441204081756401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1964916109362329596026815463821621149938664205401445935156485474750563115063914502490703771042447796542032536482755643205638154473899441204081756401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1060454015705184585806100622616064500527349878305286711618154092774076865915045928317851871160992561651930538656006066830242777688898570481 : Int) * 1964916109362329596026815463821621149938664205401445935156485474750563115063914502490703771042447796542032536482755643205638154473899441204081756401 = (1060454015705184585806100622616064500527349878305286711618154092774076865915045928317851871160992561651930538656006066830242777688898570481 : Int) * 1964916109362329596026815463821621149938664205401445935156485474750563115063914502490703771042447796542032536482755643205638154473899441204081756401 := rfl
  have hBridge19 : (q11EdgeS003G015082E0LogP5 * (q11EdgeS003G015082E0LogY ^ 2)) = q11EdgeS003G015082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E0LogY ^ 2) 5 q11EdgeS003G015082E0LogP5 q11EdgeS003G015082E0LogP6 q11EdgeS003G015082E0LogP5_exact hBridge19
def q11EdgeS003G015082E0LogPositive : QI := ⟨((955659084421 : Rat) / 549755813888), ((1911318169257 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082E0LogPositive_exact : logPos q11EdgeS003G015082E0LogArgument q11EdgeS003G015082E0LogK = q11EdgeS003G015082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082E0LogArgument q11EdgeS003G015082E0LogK q11EdgeS003G015082E0LogDown q11EdgeS003G015082E0LogUp q11EdgeS003G015082E0LogY q11EdgeS003G015082E0LogH0 q11EdgeS003G015082E0LogP6 q11EdgeS003G015082E0LogPositive
    q11EdgeS003G015082E0LogDown_exact q11EdgeS003G015082E0LogUp_exact q11EdgeS003G015082E0LogY_exact q11EdgeS003G015082E0LogH0_exact q11EdgeS003G015082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E0LogDown = N3.frac (781733267267) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082E0LogUp = N3.frac (195433316817) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G015082E0LogY = N3.frac (-317778360509) (1881244895043) := rfl
  have hBridge7 : q11EdgeS003G015082E0LogH0 = N3.frac (7993426216328514940748672010853886297352742119873722560837551449964760789587879580999211467511118154379606616555233736480644) (7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995) := rfl
  have hBridge8 : q11EdgeS003G015082E0LogP6 = N3.frac (1060454015705184585806100622616064500527349878305286711618154092774076865915045928317851871160992561651930538656006066830242777688898570481) (1964916109362329596026815463821621149938664205401445935156485474750563115063914502490703771042447796542032536482755643205638154473899441204081756401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (781733267267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781733267266 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1881244895043 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1881244895042 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-317778360509 : Int) * 1 < (0 : Int) * 1881244895043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317778360508 rfl
  have hBridge16 : q11EdgeS003G015082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G015082E0LogY) = N3.frac (317778360509) (1881244895043) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-317778360509) (1881244895043))
  have hInt18 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-317778360509 : Int) * (7993426216328514940748672010853886297352742119873722560837551449964760789587879580999211467511118154379606616555233736480644 : Int) * (14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785 : Int) = (-2540137877874534643217824268628124240723854857708940701493682109651737429539604691027647288167475045828137348633290794022105193932487796 : Int) * 1881244895043 * 7916811595388861865717512286039494643288142110718084081213880056356731731338985359620396209983097682831137535345451470617995 := rfl
  have hBridge22 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogH0) = N3.frac (-2540137877874534643217824268628124240723854857708940701493682109651737429539604691027647288167475045828137348633290794022105193932487796) (14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2540137877874534643217824268628124240723854857708940701493682109651737429539604691027647288167475045828137348633290794022105193932487796 : Int) * (14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785 : Int) = (-5080275755749069286435648537256248481447709715417881402987364219303474859079209382055294576334950091656274697266581588044210387864975592 : Int) * 1 * 14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogH0)) = N3.frac (-5080275755749069286435648537256248481447709715417881402987364219303474859079209382055294576334950091656274697266581588044210387864975592) (14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1964916109362329596026815463821621149938664205401445935156485474750563115063914502490703771042447796542032536482755643205638154473899441204081756401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3696488399925635650535439047050635043890471308978064151963901500727877134003560970474849577837954007703522617433392708381806705979087175150909133363790338420243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (317778360509 : Int) * (1060454015705184585806100622616064500527349878305286711618154092774076865915045928317851871160992561651930538656006066830242777688898570481 : Int) * (3696488399925635650535439047050635043890471308978064151963901500727877134003560970474849577837954007703522617433392708381806705979087175150909133363790338420243 : Int) = (336989338505978895168680888025217103543377210242474678605200890042674430186428319176282903854258114634894591288854856243272036312416351777445963534829 : Int) * 1881244895043 * 1964916109362329596026815463821621149938664205401445935156485474750563115063914502490703771042447796542032536482755643205638154473899441204081756401 := rfl
  have hBridge32 : ((-q11EdgeS003G015082E0LogY) * q11EdgeS003G015082E0LogP6) = N3.frac (336989338505978895168680888025217103543377210242474678605200890042674430186428319176282903854258114634894591288854856243272036312416351777445963534829) (3696488399925635650535439047050635043890471308978064151963901500727877134003560970474849577837954007703522617433392708381806705979087175150909133363790338420243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1881244895043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-317778360509 : Int) * (-317778360509 : Int) * (3539082355125348085971849 : Int) = (100983086407787970739081 : Int) * 1881244895043 * 1881244895043 := rfl
  have hBridge37 : (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) = N3.frac (100983086407787970739081) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G015082E0LogY ^ 2) = (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogY) := pow_two q11EdgeS003G015082E0LogY
  have hBridge39 : (q11EdgeS003G015082E0LogY ^ 2) = N3.frac (100983086407787970739081) (3539082355125348085971849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3539082355125348085971849 - (100983086407787970739081 : Int) * 1) * (3539082355125348085971849 : Int) = (3438099268717560115232768 : Int) * 1 * 3539082355125348085971849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G015082E0LogY ^ 2)) = N3.frac (3438099268717560115232768) (3539082355125348085971849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3696488399925635650535439047050635043890471308978064151963901500727877134003560970474849577837954007703522617433392708381806705979087175150909133363790338420243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3539082355125348085971849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3591013937893272083219061519098358800100717782839981231228344217997082593974304525001109712181000275294567977669959341686967939910130478160630939122331839102976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3438099268717560115232768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (336989338505978895168680888025217103543377210242474678605200890042674430186428319176282903854258114634894591288854856243272036312416351777445963534829 : Int) * 3539082355125348085971849 * (3591013937893272083219061519098358800100717782839981231228344217997082593974304525001109712181000275294567977669959341686967939910130478160630939122331839102976 : Int) = (336989338505978895168680888025217103543377210242474678605200890042674430186428319176282903854258114634894591288854856243272036312416351777445963534829 : Int) * 3696488399925635650535439047050635043890471308978064151963901500727877134003560970474849577837954007703522617433392708381806705979087175150909133363790338420243 * (3438099268717560115232768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G015082E0LogY) * q11EdgeS003G015082E0LogP6) / ((1 : Rat) - (q11EdgeS003G015082E0LogY ^ 2))) = N3.frac (336989338505978895168680888025217103543377210242474678605200890042674430186428319176282903854258114634894591288854856243272036312416351777445963534829) (3591013937893272083219061519098358800100717782839981231228344217997082593974304525001109712181000275294567977669959341686967939910130478160630939122331839102976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3591013937893272083219061519098358800100717782839981231228344217997082593974304525001109712181000275294567977669959341686967939910130478160630939122331839102976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1795506968946636041609530759549179400050358891419990615614172108998541296987152262500554856090500137647283988834979670843483969955065239080315469561165919551488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (336989338505978895168680888025217103543377210242474678605200890042674430186428319176282903854258114634894591288854856243272036312416351777445963534829 : Int) * (1795506968946636041609530759549179400050358891419990615614172108998541296987152262500554856090500137647283988834979670843483969955065239080315469561165919551488 : Int) = (336989338505978895168680888025217103543377210242474678605200890042674430186428319176282903854258114634894591288854856243272036312416351777445963534829 : Int) * 1 * 3591013937893272083219061519098358800100717782839981231228344217997082593974304525001109712181000275294567977669959341686967939910130478160630939122331839102976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G015082E0LogY) * q11EdgeS003G015082E0LogP6) / ((1 : Rat) - (q11EdgeS003G015082E0LogY ^ 2)))) = N3.frac (336989338505978895168680888025217103543377210242474678605200890042674430186428319176282903854258114634894591288854856243272036312416351777445963534829) (1795506968946636041609530759549179400050358891419990615614172108998541296987152262500554856090500137647283988834979670843483969955065239080315469561165919551488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G015082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G015082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G015082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G015082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((195433316817 : Int) * 1099511627776 - (781733267267 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G015082E0LogUp - q11EdgeS003G015082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (781733267267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (781733267267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (781733267267 : Int) = (1 : Int) * 1099511627776 * (781733267267 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G015082E0LogUp - q11EdgeS003G015082E0LogDown) / q11EdgeS003G015082E0LogDown) = N3.frac (1) (781733267267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1795506968946636041609530759549179400050358891419990615614172108998541296987152262500554856090500137647283988834979670843483969955065239080315469561165919551488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5080275755749069286435648537256248481447709715417881402987364219303474859079209382055294576334950091656274697266581588044210387864975592 : Int) * 1795506968946636041609530759549179400050358891419990615614172108998541296987152262500554856090500137647283988834979670843483969955065239080315469561165919551488 - (336989338505978895168680888025217103543377210242474678605200890042674430186428319176282903854258114634894591288854856243272036312416351777445963534829 : Int) * 14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785) * (691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880 : Int) = (-235797646999520635012952415656393925494479681155478223232150447486999277555665667547146737674540149975525385184341374503777086969321068537303922217025310161991021 : Int) * 14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785 * 1795506968946636041609530759549179400050358891419990615614172108998541296987152262500554856090500137647283988834979670843483969955065239080315469561165919551488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082E0LogY) * q11EdgeS003G015082E0LogP6) / ((1 : Rat) - (q11EdgeS003G015082E0LogY ^ 2))))) = N3.frac (-235797646999520635012952415656393925494479681155478223232150447486999277555665667547146737674540149975525385184341374503777086969321068537303922217025310161991021) (691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G015082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (65924661926694381334273275606768996145190064735097540570397974201625671323781358820220338782772307681484635896822659804796345561285030083267350748162162688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-235797646999520635012952415656393925494479681155478223232150447486999277555665667547146737674540149975525385184341374503777086969321068537303922217025310161991021 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880) * (65924661926694381334273275606768996145190064735097540570397974201625671323781358820220338782772307681484635896822659804796345561285030083267350748162162688000000000000000000000 : Int) = (114599064650320338291608658781662162939515953310535599510703257829378462065836851236857081258462024949775403238545265601762847172641640482950677930022496254296728570909608470563 : Int) * 691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082E0LogY) * q11EdgeS003G015082E0LogP6) / ((1 : Rat) - (q11EdgeS003G015082E0LogY ^ 2))))) + ((q11EdgeS003G015082E0LogK : Rat) * L2.lo)) = N3.frac (114599064650320338291608658781662162939515953310535599510703257829378462065836851236857081258462024949775403238545265601762847172641640482950677930022496254296728570909608470563) (65924661926694381334273275606768996145190064735097540570397974201625671323781358820220338782772307681484635896822659804796345561285030083267350748162162688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1795506968946636041609530759549179400050358891419990615614172108998541296987152262500554856090500137647283988834979670843483969955065239080315469561165919551488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5080275755749069286435648537256248481447709715417881402987364219303474859079209382055294576334950091656274697266581588044210387864975592 : Int) * 1795506968946636041609530759549179400050358891419990615614172108998541296987152262500554856090500137647283988834979670843483969955065239080315469561165919551488 + (336989338505978895168680888025217103543377210242474678605200890042674430186428319176282903854258114634894591288854856243272036312416351777445963534829 : Int) * 14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785) * (691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880 : Int) = (-235797646740038844363348666376509641715062511427077771345444944960994592222806356303596931908802314007746636915472539211358847662001600576743331348391918240172691 : Int) * 14893461398842524823342966560437432094365361629484310572725254874655610710889317186713185878371727589141679835773251554590200002122098785 * 1795506968946636041609530759549179400050358891419990615614172108998541296987152262500554856090500137647283988834979670843483969955065239080315469561165919551488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082E0LogY) * q11EdgeS003G015082E0LogP6) / ((1 : Rat) - (q11EdgeS003G015082E0LogY ^ 2))))) = N3.frac (-235797646740038844363348666376509641715062511427077771345444944960994592222806356303596931908802314007746636915472539211358847662001600576743331348391918240172691) (691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (781733267267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-235797646740038844363348666376509641715062511427077771345444944960994592222806356303596931908802314007746636915472539211358847662001600576743331348391918240172691 : Int) * 781733267267 + (1 : Int) * 691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880) * (691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880 : Int) = (-235797646739154565528112206589246252066803997397465206670888064910877997544760874557069302050701575859830583769559000718257271116690499736979995303964489860156051 : Int) * 691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880 * 781733267267 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082E0LogY) * q11EdgeS003G015082E0LogP6) / ((1 : Rat) - (q11EdgeS003G015082E0LogY ^ 2))))) + ((q11EdgeS003G015082E0LogUp - q11EdgeS003G015082E0LogDown) / q11EdgeS003G015082E0LogDown)) = N3.frac (-235797646739154565528112206589246252066803997397465206670888064910877997544760874557069302050701575859830583769559000718257271116690499736979995303964489860156051) (691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G015082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (65924661926694381334273275606768996145190064735097540570397974201625671323781358820220338782772307681484635896822659804796345561285030083267350748162162688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-235797646739154565528112206589246252066803997397465206670888064910877997544760874557069302050701575859830583769559000718257271116690499736979995303964489860156051 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880) * (65924661926694381334273275606768996145190064735097540570397974201625671323781358820220338782772307681484635896822659804796345561285030083267350748162162688000000000000000000000 : Int) = (114599064675150781624940150215404785129584645688130768460623964301366316944447382259498334808215093394874560788743525093159029124139192431512169981944237802164764303879192614877 : Int) * 691270183044454876019669342426434069019388173196696387011456261964438399340053621062713619594842552994204335701467173274741328432700117045921455781048879027322880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082E0LogY) * q11EdgeS003G015082E0LogP6) / ((1 : Rat) - (q11EdgeS003G015082E0LogY ^ 2))))) + ((q11EdgeS003G015082E0LogUp - q11EdgeS003G015082E0LogDown) / q11EdgeS003G015082E0LogDown)) + ((q11EdgeS003G015082E0LogK : Rat) * L2.hi)) = N3.frac (114599064675150781624940150215404785129584645688130768460623964301366316944447382259498334808215093394874560788743525093159029124139192431512169981944237802164764303879192614877) (65924661926694381334273275606768996145190064735097540570397974201625671323781358820220338782772307681484635896822659804796345561285030083267350748162162688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (65924661926694381334273275606768996145190064735097540570397974201625671323781358820220338782772307681484635896822659804796345561285030083267350748162162688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1911318168842 : Int) * 65924661926694381334273275606768996145190064735097540570397974201625671323781358820220338782772307681484635896822659804796345561285030083267350748162162688000000000000000000000 ≤ (114599064650320338291608658781662162939515953310535599510703257829378462065836851236857081258462024949775403238545265601762847172641640482950677930022496254296728570909608470563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23354824852357551054617580212895562449341977138507908248594286255007155645004935510641292806853390147500423937259902982771034150643050059909591162002297816469850427561909157888 rfl
  have hInt115 : (114599064650320338291608658781662162939515953310535599510703257829378462065836851236857081258462024949775403238545265601762847172641640482950677930022496254296728570909608470563 : Int) * 1099511627776 < ((1911318168842 : Int)+1) * 65924661926694381334273275606768996145190064735097540570397974201625671323781358820220338782772307681484635896822659804796345561285030083267350748162162688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42569837074336830279655695393873433695848087596589632321803687946618515678776423309579045975918917533984211959562756822025311410641980023357759586159864871530149572438090842111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082E0LogY) * q11EdgeS003G015082E0LogP6) / ((1 : Rat) - (q11EdgeS003G015082E0LogY ^ 2))))) + ((q11EdgeS003G015082E0LogK : Rat) * L2.lo))) = N3.frac (1911318168842) 1099511627776 := root129_rdn_cert (1911318168842 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (65924661926694381334273275606768996145190064735097540570397974201625671323781358820220338782772307681484635896822659804796345561285030083267350748162162688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1911318169257 : Int)-1) * 65924661926694381334273275606768996145190064735097540570397974201625671323781358820220338782772307681484635896822659804796345561285030083267350748162162688000000000000000000000 < (114599064675150781624940150215404785129584645688130768460623964301366316944447382259498334808215093394874560788743525093159029124139192431512169981944237802164764303879192614877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31905955031919181981632055043537175686123021289174711247097430865507077439552985317555525660834017757629887559736628199629595620607343226986739684020736181590583240048144023551 rfl
  have hInt119 : (114599064675150781624940150215404785129584645688130768460623964301366316944447382259498334808215093394874560788743525093159029124139192431512169981944237802164764303879192614877 : Int) * 1099511627776 ≤ (1911318169257 : Int) * 65924661926694381334273275606768996145190064735097540570397974201625671323781358820220338782772307681484635896822659804796345561285030083267350748162162688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34018706894775199352641220563231820459067043445922829323300543336118593884228373502664813121938289923854748337086031605166749940677686856280611064141426506409416759951855976448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082E0LogY) * q11EdgeS003G015082E0LogP6) / ((1 : Rat) - (q11EdgeS003G015082E0LogY ^ 2))))) + ((q11EdgeS003G015082E0LogUp - q11EdgeS003G015082E0LogDown) / q11EdgeS003G015082E0LogDown)) + ((q11EdgeS003G015082E0LogK : Rat) * L2.hi))) = N3.frac (1911318169257) 1099511627776 := root129_rup_cert (1911318169257 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G015082E0LogPositive.lo = N3.frac (955659084421) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G015082E0LogPositive.hi = N3.frac (1911318169257) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1911318168842 : Int) * 549755813888 = (955659084421 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082E0LogY) * q11EdgeS003G015082E0LogP6) / ((1 : Rat) - (q11EdgeS003G015082E0LogY ^ 2))))) + ((q11EdgeS003G015082E0LogK : Rat) * L2.lo))) = q11EdgeS003G015082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1911318169257 : Int) * 1099511627776 = (1911318169257 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G015082E0LogY * q11EdgeS003G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082E0LogY) * q11EdgeS003G015082E0LogP6) / ((1 : Rat) - (q11EdgeS003G015082E0LogY ^ 2))))) + ((q11EdgeS003G015082E0LogUp - q11EdgeS003G015082E0LogDown) / q11EdgeS003G015082E0LogDown)) + ((q11EdgeS003G015082E0LogK : Rat) * L2.hi))) = q11EdgeS003G015082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G015082E0LogValue : QI := ⟨((955659084421 : Rat) / 549755813888), ((1911318169257 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082E0LogValue_exact : logI q11EdgeS003G015082E0LogArgument = q11EdgeS003G015082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082E0LogArgument q11EdgeS003G015082E0LogK q11EdgeS003G015082E0LogPositive q11EdgeS003G015082E0LogValue q11EdgeS003G015082E0LogK_exact q11EdgeS003G015082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E0LogArgument = N3.frac (146445464451201199187369094057873534764178161) (25747031906735761170500941393434354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt7 : (0 : Int) * 25747031906735761170500941393434354025000000 < (146445464451201199187369094057873534764178161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146445464451201199187369094057873534764178160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082E0LogPositive.lo = N3.frac (955659084421) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G015082E0LogPositive.hi = N3.frac (1911318169257) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G015082E0LogValue.lo = N3.frac (955659084421) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G015082E0LogValue.hi = N3.frac (1911318169257) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (955659084421 : Int) * 549755813888 = (955659084421 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G015082E0LogPositive.lo = q11EdgeS003G015082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1911318169257 : Int) * 1099511627776 = (1911318169257 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G015082E0LogPositive.hi = q11EdgeS003G015082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082E0AtanMagnitude : Rat := ((12020862171456346721881 : Rat) / 1394394888850000000000)
def q11EdgeS003G015082E0AtanReduced : Rat := ((1394394888850000000000 : Rat) / 12020862171456346721881)
def q11EdgeS003G015082E0AtanRatio : Rat := ((1394394888850000000000 : Rat) / 12020862171456346721881)
def q11EdgeS003G015082E0AtanDown : Rat := ((63770525447 : Rat) / 549755813888)
def q11EdgeS003G015082E0AtanUp : Rat := ((127541050895 : Rat) / 1099511627776)
def q11EdgeS003G015082E0AtanIndex : Nat := 0
theorem q11EdgeS003G015082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082E0AtanArgument = q11EdgeS003G015082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082E0AtanArgument = N3.frac (12020862171456346721881) (1394394888850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (0 : Int) * 1394394888850000000000 ≤ (12020862171456346721881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12020862171456346721881 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082E0AtanMagnitude = N3.frac (12020862171456346721881) (1394394888850000000000) := rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12020862171456346721881 : Int) * 1394394888850000000000 = (12020862171456346721881 : Int) * 1394394888850000000000 := rfl
  have hBridge11 : q11EdgeS003G015082E0AtanArgument = q11EdgeS003G015082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082E0AtanMagnitude = q11EdgeS003G015082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G015082E0AtanMagnitude = N3.frac (12020862171456346721881) (1394394888850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (1 : Int) * 1394394888850000000000 < (12020862171456346721881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10626467282606346721880 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12020862171456346721881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12020862171456346721881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1394394888850000000000 * (12020862171456346721881 : Int) = (1394394888850000000000 : Int) * 1 * (12020862171456346721881 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082E0AtanMagnitude) = N3.frac (1394394888850000000000) (12020862171456346721881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082E0AtanReduced = N3.frac (1394394888850000000000) (12020862171456346721881) := rfl
  have hInt14 : (12020862171456346721881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12020862171456346721881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1394394888850000000000 : Int) * 12020862171456346721881 = (1394394888850000000000 : Int) * 12020862171456346721881 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082E0AtanMagnitude) = q11EdgeS003G015082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082E0AtanIndex_exact : atIdx q11EdgeS003G015082E0AtanReduced = q11EdgeS003G015082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G015082E0AtanReduced = N3.frac (1394394888850000000000) (12020862171456346721881) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12020862171456346721881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12020862171456346721880 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1394394888850000000000 : Int) * 8 < (1 : Int) * 12020862171456346721881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 865703060656346721880 rfl
  have hBridge13 : q11EdgeS003G015082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G015082E0AtanIndex]
theorem q11EdgeS003G015082E0AtanRatio_exact : (q11EdgeS003G015082E0AtanReduced - (q11EdgeS003G015082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082E0AtanReduced * ((q11EdgeS003G015082E0AtanIndex : Rat) / 4)) = q11EdgeS003G015082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G015082E0AtanReduced = N3.frac (1394394888850000000000) (12020862171456346721881) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G015082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G015082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G015082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12020862171456346721881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12020862171456346721881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1394394888850000000000 : Int) * 1 - (0 : Int) * 12020862171456346721881) * (12020862171456346721881 : Int) = (1394394888850000000000 : Int) * 12020862171456346721881 * 1 := rfl
  have hBridge16 : (q11EdgeS003G015082E0AtanReduced - ((q11EdgeS003G015082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1394394888850000000000) (12020862171456346721881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12020862171456346721881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394394888850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12020862171456346721881 * 1 := rfl
  have hBridge22 : (q11EdgeS003G015082E0AtanReduced * ((q11EdgeS003G015082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082E0AtanReduced * ((q11EdgeS003G015082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12020862171456346721881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12020862171456346721881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1394394888850000000000 : Int) * 1 * (12020862171456346721881 : Int) = (1394394888850000000000 : Int) * 12020862171456346721881 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082E0AtanReduced - ((q11EdgeS003G015082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082E0AtanReduced * ((q11EdgeS003G015082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1394394888850000000000) (12020862171456346721881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082E0AtanRatio = N3.frac (1394394888850000000000) (12020862171456346721881) := rfl
  have hInt35 : (12020862171456346721881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12020862171456346721881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1394394888850000000000 : Int) * 12020862171456346721881 = (1394394888850000000000 : Int) * 12020862171456346721881 := rfl
  have hBridge38 : ((q11EdgeS003G015082E0AtanReduced - ((q11EdgeS003G015082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082E0AtanReduced * ((q11EdgeS003G015082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082E0AtanDown_exact : rdn q11EdgeS003G015082E0AtanRatio = q11EdgeS003G015082E0AtanDown := by
  have hBridge1 : q11EdgeS003G015082E0AtanRatio = N3.frac (1394394888850000000000) (12020862171456346721881) := rfl
  have hInt2 : 0 < (12020862171456346721881 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (127541050894 : Int) * 12020862171456346721881 ≤ (1394394888850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2524821342865315588386 rfl
  have hInt4 : (1394394888850000000000 : Int) * 1099511627776 < ((127541050894 : Int)+1) * 12020862171456346721881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9496040828591031133494 rfl
  have hBridge5 : (rdn q11EdgeS003G015082E0AtanRatio) = N3.frac (127541050894) 1099511627776 := root129_rdn_cert (127541050894 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127541050894 : Int) * 549755813888 = (63770525447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082E0AtanRatio) = q11EdgeS003G015082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082E0AtanUp_exact : rup q11EdgeS003G015082E0AtanRatio = q11EdgeS003G015082E0AtanUp := by
  have hBridge1 : q11EdgeS003G015082E0AtanRatio = N3.frac (1394394888850000000000) (12020862171456346721881) := rfl
  have hInt2 : 0 < (12020862171456346721881 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((127541050895 : Int)-1) * 12020862171456346721881 < (1394394888850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2524821342865315588385 rfl
  have hInt4 : (1394394888850000000000 : Int) * 1099511627776 ≤ (127541050895 : Int) * 12020862171456346721881 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9496040828591031133495 rfl
  have hBridge5 : (rup q11EdgeS003G015082E0AtanRatio) = N3.frac (127541050895) 1099511627776 := root129_rup_cert (127541050895 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082E0AtanUp = N3.frac (127541050895) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127541050895 : Int) * 1099511627776 = (127541050895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082E0AtanRatio) = q11EdgeS003G015082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082E0AtanH0 : Rat := ((8698911797985958706649073810757111409135433435671635049924029230130095442153532502881664355989056178911198712898461899637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G015082E0AtanH1 : Rat := ((9559910524446175189078778315862046558352313960281988209897781593997179469838403587562999272519547 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G015082E0AtanH2 : Rat := ((18949668248039362823193662365440912585414223872820466503708324971499647637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G015082E0AtanH3 : Rat := ((8949444216530498443190013020529094900227615140575 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G015082E0AtanH4 : Rat := ((3287945884698151959493703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G015082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082E0AtanP1 : Rat := ((4066679915786474549809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G015082E0AtanP2 : Rat := ((16537885537461087736352396989967269221936481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G015082E0AtanP3 : Rat := ((67254286964768611674344589183509552558709319439446710601668682129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G015082E0AtanP4 : Rat := ((273501658050164610781833352531938649094375773922978932764855219055017023336579598663361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G015082E0AtanP5 : Rat := ((1112243699726904578497292414621735393732548538615665995192922955200393796849313130514518712034975740617848049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G015082E0AtanP6 : Rat := ((4523139115139445197517093799042822601651831936563058279057543097699950293031743576165746609056583186468866407254894234847643972641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G015082E0AtanH6_exact : hsum (-q11EdgeS003G015082E0AtanDown ^ 2) 6 0 = q11EdgeS003G015082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge8 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (-4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082E0AtanH5_exact : hsum (-q11EdgeS003G015082E0AtanDown ^ 2) 5 1 = q11EdgeS003G015082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge8 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (-4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4066679915786474549809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH6)) = q11EdgeS003G015082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082E0AtanDown ^ 2) 5 0 q11EdgeS003G015082E0AtanH6 q11EdgeS003G015082E0AtanH5 q11EdgeS003G015082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fa11041e589ec1ef : q11EdgeS003G015082E0AtanH4 = N3.frac (3287945884698151959493703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanH4_exact : hsum (-q11EdgeS003G015082E0AtanDown ^ 2) 4 2 = q11EdgeS003G015082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge8 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (-4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E0AtanH4 = N3.frac (3287945884698151959493703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fa11041e589ec1ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4066679915786474549809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4066679915786474549809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH5) = N3.frac (-4066679915786474549809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4066679915786474549809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3287945884698151959493703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH5)) = N3.frac (3287945884698151959493703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3287945884698151959493703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3287945884698151959493703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH5)) = q11EdgeS003G015082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082E0AtanDown ^ 2) 4 1 q11EdgeS003G015082E0AtanH5 q11EdgeS003G015082E0AtanH4 q11EdgeS003G015082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_279e3b2c94cda581 : q11EdgeS003G015082E0AtanH3 = N3.frac (8949444216530498443190013020529094900227615140575) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanH3_exact : hsum (-q11EdgeS003G015082E0AtanDown ^ 2) 3 3 = q11EdgeS003G015082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge8 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (-4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E0AtanH3 = N3.frac (8949444216530498443190013020529094900227615140575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_279e3b2c94cda581
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082E0AtanH4 = N3.frac (3287945884698151959493703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fa11041e589ec1ef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4066679915786474549809 : Int) * (3287945884698151959493703 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-13371023493494766170755268843272326270495352727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH4) = N3.frac (-13371023493494766170755268843272326270495352727) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-13371023493494766170755268843272326270495352727 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8949444216530498443190013020529094900227615140575 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH4)) = N3.frac (8949444216530498443190013020529094900227615140575) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8949444216530498443190013020529094900227615140575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8949444216530498443190013020529094900227615140575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH4)) = q11EdgeS003G015082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082E0AtanDown ^ 2) 3 2 q11EdgeS003G015082E0AtanH4 q11EdgeS003G015082E0AtanH3 q11EdgeS003G015082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fdcfaa51c9e1c964 : q11EdgeS003G015082E0AtanH2 = N3.frac (18949668248039362823193662365440912585414223872820466503708324971499647637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanH2_exact : hsum (-q11EdgeS003G015082E0AtanDown ^ 2) 2 4 = q11EdgeS003G015082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge8 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (-4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E0AtanH2 = N3.frac (18949668248039362823193662365440912585414223872820466503708324971499647637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fdcfaa51c9e1c964
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082E0AtanH3 = N3.frac (8949444216530498443190013020529094900227615140575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_279e3b2c94cda581
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4066679915786474549809 : Int) * (8949444216530498443190013020529094900227615140575 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-36394525052815999115096176958200393756050039607169005440438435374400175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH3) = N3.frac (-36394525052815999115096176958200393756050039607169005440438435374400175) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-36394525052815999115096176958200393756050039607169005440438435374400175 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18949668248039362823193662365440912585414223872820466503708324971499647637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH3)) = N3.frac (18949668248039362823193662365440912585414223872820466503708324971499647637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18949668248039362823193662365440912585414223872820466503708324971499647637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18949668248039362823193662365440912585414223872820466503708324971499647637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH3)) = q11EdgeS003G015082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082E0AtanDown ^ 2) 2 3 q11EdgeS003G015082E0AtanH3 q11EdgeS003G015082E0AtanH2 q11EdgeS003G015082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f4e9ba21dc134b6f : q11EdgeS003G015082E0AtanH1 = N3.frac (9559910524446175189078778315862046558352313960281988209897781593997179469838403587562999272519547) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanH1_exact : hsum (-q11EdgeS003G015082E0AtanDown ^ 2) 1 5 = q11EdgeS003G015082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge8 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (-4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E0AtanH1 = N3.frac (9559910524446175189078778315862046558352313960281988209897781593997179469838403587562999272519547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f4e9ba21dc134b6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082E0AtanH2 = N3.frac (18949668248039362823193662365440912585414223872820466503708324971499647637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fdcfaa51c9e1c964
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4066679915786474549809 : Int) * (18949668248039362823193662365440912585414223872820466503708324971499647637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-77062235275118346726886022520112396202856833944316279511722535044475933585970768985911705651333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH2) = N3.frac (-77062235275118346726886022520112396202856833944316279511722535044475933585970768985911705651333) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-77062235275118346726886022520112396202856833944316279511722535044475933585970768985911705651333 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9559910524446175189078778315862046558352313960281988209897781593997179469838403587562999272519547 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH2)) = N3.frac (9559910524446175189078778315862046558352313960281988209897781593997179469838403587562999272519547) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9559910524446175189078778315862046558352313960281988209897781593997179469838403587562999272519547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9559910524446175189078778315862046558352313960281988209897781593997179469838403587562999272519547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH2)) = q11EdgeS003G015082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082E0AtanDown ^ 2) 1 4 q11EdgeS003G015082E0AtanH2 q11EdgeS003G015082E0AtanH1 q11EdgeS003G015082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a01b0c3c5e8d69d9 : q11EdgeS003G015082E0AtanH0 = N3.frac (8698911797985958706649073810757111409135433435671635049924029230130095442153532502881664355989056178911198712898461899637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanH0_exact : hsum (-q11EdgeS003G015082E0AtanDown ^ 2) 0 6 = q11EdgeS003G015082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge8 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (-4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082E0AtanH0 = N3.frac (8698911797985958706649073810757111409135433435671635049924029230130095442153532502881664355989056178911198712898461899637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a01b0c3c5e8d69d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082E0AtanH1 = N3.frac (9559910524446175189078778315862046558352313960281988209897781593997179469838403587562999272519547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f4e9ba21dc134b6f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4066679915786474549809 : Int) * (9559910524446175189078778315862046558352313960281988209897781593997179469838403587562999272519547 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-38877096126481003465926121850736388279049544946782403160184315195435817893688922305563328694222713594079110231977616523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH1) = N3.frac (-38877096126481003465926121850736388279049544946782403160184315195435817893688922305563328694222713594079110231977616523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-38877096126481003465926121850736388279049544946782403160184315195435817893688922305563328694222713594079110231977616523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8698911797985958706649073810757111409135433435671635049924029230130095442153532502881664355989056178911198712898461899637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH1)) = N3.frac (8698911797985958706649073810757111409135433435671635049924029230130095442153532502881664355989056178911198712898461899637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8698911797985958706649073810757111409135433435671635049924029230130095442153532502881664355989056178911198712898461899637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8698911797985958706649073810757111409135433435671635049924029230130095442153532502881664355989056178911198712898461899637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082E0AtanDown ^ 2)) * q11EdgeS003G015082E0AtanH1)) = q11EdgeS003G015082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082E0AtanDown ^ 2) 0 5 q11EdgeS003G015082E0AtanH1 q11EdgeS003G015082E0AtanH0 q11EdgeS003G015082E0AtanH1_exact hBridge33
theorem q11EdgeS003G015082E0AtanP0_exact : (q11EdgeS003G015082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G015082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_983c7d0fca560cb3 : q11EdgeS003G015082E0AtanP1 = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanP1_exact : (q11EdgeS003G015082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G015082E0AtanP1 = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_983c7d0fca560cb3
  have hBridge2 : q11EdgeS003G015082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge10 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4066679915786474549809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E0AtanP0 * (q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4066679915786474549809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4066679915786474549809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082E0AtanP0 * (q11EdgeS003G015082E0AtanDown ^ 2)) = q11EdgeS003G015082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E0AtanDown ^ 2) 0 q11EdgeS003G015082E0AtanP0 q11EdgeS003G015082E0AtanP1 q11EdgeS003G015082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa3c3e1a8a513638 : q11EdgeS003G015082E0AtanP2 = N3.frac (16537885537461087736352396989967269221936481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanP2_exact : (q11EdgeS003G015082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G015082E0AtanP2 = N3.frac (16537885537461087736352396989967269221936481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fa3c3e1a8a513638
  have hBridge2 : q11EdgeS003G015082E0AtanP1 = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_983c7d0fca560cb3
  have hBridge3 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge10 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4066679915786474549809 : Int) * (4066679915786474549809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (16537885537461087736352396989967269221936481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E0AtanP1 * (q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (16537885537461087736352396989967269221936481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16537885537461087736352396989967269221936481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (16537885537461087736352396989967269221936481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082E0AtanP1 * (q11EdgeS003G015082E0AtanDown ^ 2)) = q11EdgeS003G015082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E0AtanDown ^ 2) 1 q11EdgeS003G015082E0AtanP1 q11EdgeS003G015082E0AtanP2 q11EdgeS003G015082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b8667bd89f17beac : q11EdgeS003G015082E0AtanP3 = N3.frac (67254286964768611674344589183509552558709319439446710601668682129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanP3_exact : (q11EdgeS003G015082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G015082E0AtanP3 = N3.frac (67254286964768611674344589183509552558709319439446710601668682129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b8667bd89f17beac
  have hBridge2 : q11EdgeS003G015082E0AtanP2 = N3.frac (16537885537461087736352396989967269221936481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fa3c3e1a8a513638
  have hBridge3 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge10 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16537885537461087736352396989967269221936481 : Int) * (4066679915786474549809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (67254286964768611674344589183509552558709319439446710601668682129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E0AtanP2 * (q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (67254286964768611674344589183509552558709319439446710601668682129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67254286964768611674344589183509552558709319439446710601668682129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (67254286964768611674344589183509552558709319439446710601668682129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082E0AtanP2 * (q11EdgeS003G015082E0AtanDown ^ 2)) = q11EdgeS003G015082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E0AtanDown ^ 2) 2 q11EdgeS003G015082E0AtanP2 q11EdgeS003G015082E0AtanP3 q11EdgeS003G015082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b16c083c96668b50 : q11EdgeS003G015082E0AtanP4 = N3.frac (273501658050164610781833352531938649094375773922978932764855219055017023336579598663361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanP4_exact : (q11EdgeS003G015082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G015082E0AtanP4 = N3.frac (273501658050164610781833352531938649094375773922978932764855219055017023336579598663361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b16c083c96668b50
  have hBridge2 : q11EdgeS003G015082E0AtanP3 = N3.frac (67254286964768611674344589183509552558709319439446710601668682129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b8667bd89f17beac
  have hBridge3 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge10 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67254286964768611674344589183509552558709319439446710601668682129 : Int) * (4066679915786474549809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (273501658050164610781833352531938649094375773922978932764855219055017023336579598663361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E0AtanP3 * (q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (273501658050164610781833352531938649094375773922978932764855219055017023336579598663361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (273501658050164610781833352531938649094375773922978932764855219055017023336579598663361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (273501658050164610781833352531938649094375773922978932764855219055017023336579598663361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082E0AtanP3 * (q11EdgeS003G015082E0AtanDown ^ 2)) = q11EdgeS003G015082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E0AtanDown ^ 2) 3 q11EdgeS003G015082E0AtanP3 q11EdgeS003G015082E0AtanP4 q11EdgeS003G015082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e817e339b907af28 : q11EdgeS003G015082E0AtanP5 = N3.frac (1112243699726904578497292414621735393732548538615665995192922955200393796849313130514518712034975740617848049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanP5_exact : (q11EdgeS003G015082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G015082E0AtanP5 = N3.frac (1112243699726904578497292414621735393732548538615665995192922955200393796849313130514518712034975740617848049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e817e339b907af28
  have hBridge2 : q11EdgeS003G015082E0AtanP4 = N3.frac (273501658050164610781833352531938649094375773922978932764855219055017023336579598663361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b16c083c96668b50
  have hBridge3 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge10 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (273501658050164610781833352531938649094375773922978932764855219055017023336579598663361 : Int) * (4066679915786474549809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1112243699726904578497292414621735393732548538615665995192922955200393796849313130514518712034975740617848049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E0AtanP4 * (q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (1112243699726904578497292414621735393732548538615665995192922955200393796849313130514518712034975740617848049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1112243699726904578497292414621735393732548538615665995192922955200393796849313130514518712034975740617848049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1112243699726904578497292414621735393732548538615665995192922955200393796849313130514518712034975740617848049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082E0AtanP4 * (q11EdgeS003G015082E0AtanDown ^ 2)) = q11EdgeS003G015082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E0AtanDown ^ 2) 4 q11EdgeS003G015082E0AtanP4 q11EdgeS003G015082E0AtanP5 q11EdgeS003G015082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e023b3018614fc6 : q11EdgeS003G015082E0AtanP6 = N3.frac (4523139115139445197517093799042822601651831936563058279057543097699950293031743576165746609056583186468866407254894234847643972641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanP6_exact : (q11EdgeS003G015082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G015082E0AtanP6 = N3.frac (4523139115139445197517093799042822601651831936563058279057543097699950293031743576165746609056583186468866407254894234847643972641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e023b3018614fc6
  have hBridge2 : q11EdgeS003G015082E0AtanP5 = N3.frac (1112243699726904578497292414621735393732548538615665995192922955200393796849313130514518712034975740617848049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e817e339b907af28
  have hBridge3 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63770525447 : Int) * (63770525447 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4066679915786474549809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082E0AtanDown ^ 2) = (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanDown) := pow_two q11EdgeS003G015082E0AtanDown
  have hBridge10 : (q11EdgeS003G015082E0AtanDown ^ 2) = N3.frac (4066679915786474549809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1112243699726904578497292414621735393732548538615665995192922955200393796849313130514518712034975740617848049 : Int) * (4066679915786474549809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4523139115139445197517093799042822601651831936563058279057543097699950293031743576165746609056583186468866407254894234847643972641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082E0AtanP5 * (q11EdgeS003G015082E0AtanDown ^ 2)) = N3.frac (4523139115139445197517093799042822601651831936563058279057543097699950293031743576165746609056583186468866407254894234847643972641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4523139115139445197517093799042822601651831936563058279057543097699950293031743576165746609056583186468866407254894234847643972641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4523139115139445197517093799042822601651831936563058279057543097699950293031743576165746609056583186468866407254894234847643972641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082E0AtanP5 * (q11EdgeS003G015082E0AtanDown ^ 2)) = q11EdgeS003G015082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082E0AtanDown ^ 2) 5 q11EdgeS003G015082E0AtanP5 q11EdgeS003G015082E0AtanP6 q11EdgeS003G015082E0AtanP5_exact hBridge19
def q11EdgeS003G015082E0AtanSeries : QI := ⟨((2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153 : Rat) / (45045 * 2 ^ 507)), ((2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G015082E0AtanShifted : QI := ⟨((2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153 : Rat) / (45045 * 2 ^ 507)), ((2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G015082E0AtanPositive : QI := ⟨((523891485013209983709274847712479648996436411890675621783473015563338192543750192473850896346749795892823090687015302312624911359723604246380709574021147222150052971976221 : Rat) / (859165191650390625 * 2 ^ 507)), ((523891485013575514391253211643747633072721288471701861581249482666267550811328325133499223693386787428829237226703515877132545655512482092224091936807901919744806188837347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G015082E0AtanValue : QI := ⟨((200016905555 : Rat) / 137438953472), ((800067622221 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_20658a15f3ad4e05 : q11EdgeS003G015082E0AtanSeries.lo = N3.frac (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86744966348ae1d3 : q11EdgeS003G015082E0AtanSeries.hi = N3.frac (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanSeries_exact : atser q11EdgeS003G015082E0AtanRatio = q11EdgeS003G015082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082E0AtanRatio q11EdgeS003G015082E0AtanDown q11EdgeS003G015082E0AtanUp q11EdgeS003G015082E0AtanH0 q11EdgeS003G015082E0AtanP6 q11EdgeS003G015082E0AtanSeries
    q11EdgeS003G015082E0AtanDown_exact q11EdgeS003G015082E0AtanUp_exact q11EdgeS003G015082E0AtanH0_exact q11EdgeS003G015082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E0AtanDown = N3.frac (63770525447) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G015082E0AtanUp = N3.frac (127541050895) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G015082E0AtanH0 = N3.frac (8698911797985958706649073810757111409135433435671635049924029230130095442153532502881664355989056178911198712898461899637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a01b0c3c5e8d69d9
  have hBridge7 : q11EdgeS003G015082E0AtanP6 = N3.frac (4523139115139445197517093799042822601651831936563058279057543097699950293031743576165746609056583186468866407254894234847643972641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e023b3018614fc6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (63770525447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63770525447 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G015082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (63770525447 : Int) * (8698911797985958706649073810757111409135433435671635049924029230130095442153532502881664355989056178911198712898461899637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (554734176174672103051055969547867635452485186178872640487277421436783070514390560955956777643312973910769182274165011697961268562739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanH0) = N3.frac (554734176174672103051055969547867635452485186178872640487277421436783070514390560955956777643312973910769182274165011697961268562739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63770525447 : Int) * (4523139115139445197517093799042822601651831936563058279057543097699950293031743576165746609056583186468866407254894234847643972641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (288442958042321052921725771329346222961344892744761797704783079289173887332415910502656526822596798755585191297091698218645274125299062295527 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanP6) = N3.frac (288442958042321052921725771329346222961344892744761797704783079289173887332415910502656526822596798755585191297091698218645274125299062295527) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (288442958042321052921725771329346222961344892744761797704783079289173887332415910502656526822596798755585191297091698218645274125299062295527 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (288442958042321052921725771329346222961344892744761797704783079289173887332415910502656526822596798755585191297091698218645274125299062295527 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanP6) / (13 : Rat)) = N3.frac (288442958042321052921725771329346222961344892744761797704783079289173887332415910502656526822596798755585191297091698218645274125299062295527) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((554734176174672103051055969547867635452485186178872640487277421436783070514390560955956777643312973910769182274165011697961268562739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (288442958042321052921725771329346222961344892744761797704783079289173887332415910502656526822596798755585191297091698218645274125299062295527 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanH0) - ((q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanP6) / (13 : Rat))) = N3.frac (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((554734176174672103051055969547867635452485186178872640487277421436783070514390560955956777643312973910769182274165011697961268562739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (288442958042321052921725771329346222961344892744761797704783079289173887332415910502656526822596798755585191297091698218645274125299062295527 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2179555522951687051242864669093657974364132725264729044171492830802802242321977507811594978129593100693043437218879898767446913632756076529093201743331023263 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanH0) + ((q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanP6) / (13 : Rat))) = N3.frac (2179555522951687051242864669093657974364132725264729044171492830802802242321977507811594978129593100693043437218879898767446913632756076529093201743331023263) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((127541050895 : Int) * 549755813888 - (63770525447 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G015082E0AtanUp - q11EdgeS003G015082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2179555522951687051242864669093657974364132725264729044171492830802802242321977507811594978129593100693043437218879898767446913632756076529093201743331023263 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanH0) + ((q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G015082E0AtanUp - q11EdgeS003G015082E0AtanDown)) = N3.frac (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G015082E0AtanSeries.lo = N3.frac (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20658a15f3ad4e05
  have hBridge52 : q11EdgeS003G015082E0AtanSeries.hi = N3.frac (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86744966348ae1d3
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanH0) - ((q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanP6) / (13 : Rat))) = q11EdgeS003G015082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanH0) + ((q11EdgeS003G015082E0AtanDown * q11EdgeS003G015082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G015082E0AtanUp - q11EdgeS003G015082E0AtanDown)) = q11EdgeS003G015082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aba7b57b01724f05 : q11EdgeS003G015082E0AtanShifted.lo = N3.frac (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a4e74d9fb0ad1a3 : q11EdgeS003G015082E0AtanShifted.hi = N3.frac (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanShifted_exact : atanS q11EdgeS003G015082E0AtanReduced = q11EdgeS003G015082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082E0AtanReduced q11EdgeS003G015082E0AtanRatio q11EdgeS003G015082E0AtanIndex q11EdgeS003G015082E0AtanSeries q11EdgeS003G015082E0AtanShifted
    q11EdgeS003G015082E0AtanIndex_exact q11EdgeS003G015082E0AtanRatio_exact q11EdgeS003G015082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E0AtanSeries.lo = N3.frac (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20658a15f3ad4e05
  have hBridge5 : q11EdgeS003G015082E0AtanSeries.hi = N3.frac (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86744966348ae1d3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G015082E0AtanSeries.lo) = N3.frac (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G015082E0AtanSeries.hi) = N3.frac (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G015082E0AtanShifted.lo = N3.frac (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aba7b57b01724f05
  have hBridge17 : q11EdgeS003G015082E0AtanShifted.hi = N3.frac (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a4e74d9fb0ad1a3
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G015082E0AtanSeries.lo) = q11EdgeS003G015082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G015082E0AtanSeries.hi) = q11EdgeS003G015082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G015082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5ce5f15f75a534d6 : q11EdgeS003G015082E0AtanPositive.lo = N3.frac (523891485013209983709274847712479648996436411890675621783473015563338192543750192473850896346749795892823090687015302312624911359723604246380709574021147222150052971976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_217e574bbd8f67d8 : q11EdgeS003G015082E0AtanPositive.hi = N3.frac (523891485013575514391253211643747633072721288471701861581249482666267550811328325133499223693386787428829237226703515877132545655512482092224091936807901919744806188837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G015082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082E0AtanPositive_exact : atanP q11EdgeS003G015082E0AtanMagnitude = q11EdgeS003G015082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082E0AtanMagnitude q11EdgeS003G015082E0AtanReduced q11EdgeS003G015082E0AtanShifted q11EdgeS003G015082E0AtanPositive
    q11EdgeS003G015082E0AtanReduced_exact q11EdgeS003G015082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E0AtanMagnitude = N3.frac (12020862171456346721881) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (1 : Int) * 1394394888850000000000 < (12020862171456346721881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10626467282606346721880 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082E0AtanShifted.lo = N3.frac (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aba7b57b01724f05
  have hBridge24 : q11EdgeS003G015082E0AtanShifted.hi = N3.frac (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a4e74d9fb0ad1a3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2179555522968852476468570707919657003565308650099011954735011339773804528118648024165981738671380110997303080265864078956944443091780179808447882018187205023 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (523891485013209983709274847712479648996436411890675621783473015563338192543750192473850896346749795892823090687015302312624911359723604246380709574021147222150052971976221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082E0AtanShifted.hi) = N3.frac (523891485013209983709274847712479648996436411890675621783473015563338192543750192473850896346749795892823090687015302312624911359723604246380709574021147222150052971976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2179555522949688141543631384196910414768820355939606924064771631544708095582503532772381335869809690962162841403503693391758068164100864779404879241623021153 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (523891485013575514391253211643747633072721288471701861581249482666267550811328325133499223693386787428829237226703515877132545655512482092224091936807901919744806188837347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082E0AtanShifted.lo) = N3.frac (523891485013575514391253211643747633072721288471701861581249482666267550811328325133499223693386787428829237226703515877132545655512482092224091936807901919744806188837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082E0AtanPositive.lo = N3.frac (523891485013209983709274847712479648996436411890675621783473015563338192543750192473850896346749795892823090687015302312624911359723604246380709574021147222150052971976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ce5f15f75a534d6
  have hBridge46 : q11EdgeS003G015082E0AtanPositive.hi = N3.frac (523891485013575514391253211643747633072721288471701861581249482666267550811328325133499223693386787428829237226703515877132545655512482092224091936807901919744806188837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_217e574bbd8f67d8
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (523891485013209983709274847712479648996436411890675621783473015563338192543750192473850896346749795892823090687015302312624911359723604246380709574021147222150052971976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (523891485013209983709274847712479648996436411890675621783473015563338192543750192473850896346749795892823090687015302312624911359723604246380709574021147222150052971976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082E0AtanShifted.hi) = q11EdgeS003G015082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (523891485013575514391253211643747633072721288471701861581249482666267550811328325133499223693386787428829237226703515877132545655512482092224091936807901919744806188837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (523891485013575514391253211643747633072721288471701861581249482666267550811328325133499223693386787428829237226703515877132545655512482092224091936807901919744806188837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082E0AtanShifted.lo) = q11EdgeS003G015082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082E0AtanValue_exact : atanI q11EdgeS003G015082E0AtanArgument = q11EdgeS003G015082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082E0AtanArgument q11EdgeS003G015082E0AtanMagnitude q11EdgeS003G015082E0AtanPositive q11EdgeS003G015082E0AtanValue
    q11EdgeS003G015082E0AtanMagnitude_exact q11EdgeS003G015082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E0AtanArgument = N3.frac (12020862171456346721881) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (0 : Int) * 1394394888850000000000 ≤ (12020862171456346721881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12020862171456346721881 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082E0AtanPositive.lo = N3.frac (523891485013209983709274847712479648996436411890675621783473015563338192543750192473850896346749795892823090687015302312624911359723604246380709574021147222150052971976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ce5f15f75a534d6
  have hBridge10 : q11EdgeS003G015082E0AtanPositive.hi = N3.frac (523891485013575514391253211643747633072721288471701861581249482666267550811328325133499223693386787428829237226703515877132545655512482092224091936807901919744806188837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_217e574bbd8f67d8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1600135244440 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (523891485013209983709274847712479648996436411890675621783473015563338192543750192473850896346749795892823090687015302312624911359723604246380709574021147222150052971976221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 186834967021316582339334135475365794304628685951983069440845637119499993684205775328074765539017955512220336972407514011690079304593644858019866595257425742201263275114496 rfl
  have hInt13 : (523891485013209983709274847712479648996436411890675621783473015563338192543750192473850896346749795892823090687015302312624911359723604246380709574021147222150052971976221 : Int) * 1099511627776 < ((1600135244440 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 173150091408082125020881025397679136876032058589056611814708219511091673452143261109222356796969233840469337555243714988823083100458619619732046308217774257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G015082E0AtanPositive.lo) = N3.frac (1600135244440) 1099511627776 := root129_rdn_cert (1600135244440 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1600135244442 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (523891485013575514391253211643747633072721288471701861581249482666267550811328325133499223693386787428829237226703515877132545655512482092224091936807901919744806188837347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 228755143736020189060906729992353271419390418032659797913665427212824332420257331507311206332683461953308146278068449552929459219223117645501578816603967210190240871350271 rfl
  have hInt17 : (523891485013575514391253211643747633072721288471701861581249482666267550811328325133499223693386787428829237226703515877132545655512482092224091936807901919744806188837347 : Int) * 1099511627776 ≤ (1600135244442 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131229914693378518299308430880691659761270326508379883341888429417767334716091704929985916003303727399381528249582779447583703185829146832250334086871232789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G015082E0AtanPositive.hi) = N3.frac (1600135244442) 1099511627776 := root129_rup_cert (1600135244442 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082E0AtanValue.lo = N3.frac (200016905555) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G015082E0AtanValue.hi = N3.frac (800067622221) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1600135244440 : Int) * 137438953472 = (200016905555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082E0AtanPositive.lo) = q11EdgeS003G015082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1600135244442 : Int) * 549755813888 = (800067622221 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082E0AtanPositive.hi) = q11EdgeS003G015082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082E0 : EV := ⟨⟨((98930556105 : Rat) / 1099511627776), ((49465278299 : Rat) / 549755813888)⟩, ⟨((955659084421 : Rat) / 1099511627776), ((1911318169257 : Rat) / 2199023255552)⟩, ⟨((200016905555 : Rat) / 137438953472), ((800067622221 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G015082E0AtU_exact : edge q11EdgeS003G015082E0U q11EdgeS003G015082Y = q11EdgeS003G015082E0 := by
  refine q11Edge082_exact q11EdgeS003G015082E0U q11EdgeS003G015082Y q11EdgeS003G015082E0LogArgument q11EdgeS003G015082E0AtanArgument q11EdgeS003G015082E0LogValue q11EdgeS003G015082E0AtanValue q11EdgeS003G015082E0
    q11EdgeS003G015082E0LogArgument_exact q11EdgeS003G015082E0AtanArgument_exact q11EdgeS003G015082E0LogValue_exact q11EdgeS003G015082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082E0U = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge5 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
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
  have hInt17 : 0 < (5074153319198756845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5074153319198756844999 rfl
  have hInt18 : (0 : Int) * 5074153319198756845000 ≤ (12020862171456346721881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12020862171456346721881 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082E0LogValue.lo = N3.frac (955659084421) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G015082E0LogValue.hi = N3.frac (1911318169257) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (955659084421 : Int) * (1099511627776 : Int) = (955659084421 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.lo) = N3.frac (955659084421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1911318169257 : Int) * (2199023255552 : Int) = (1911318169257 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.hi) = N3.frac (1911318169257) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082E0AtanValue.lo = N3.frac (200016905555) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G015082E0AtanValue.hi = N3.frac (800067622221) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((955659084421 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-143852543355 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.lo) - (1 : Rat)) = N3.frac (-143852543355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1115818115115443690144314425344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12020862171456346721881 : Int) * (-143852543355 : Int) * (1115818115115443690144314425344000 : Int) = (-345846319336780712059859735930151 : Int) * 5074153319198756845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.lo) - (1 : Rat))) = N3.frac (-345846319336780712059859735930151) (1115818115115443690144314425344000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1089666128042425478656557056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (200016905555 : Int) * (1089666128042425478656557056 : Int) = (435785235608570582127734375 : Int) * 1014830663839751369 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082E0AtanValue.lo) = N3.frac (435785235608570582127734375) (1089666128042425478656557056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1115818115115443690144314425344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1089666128042425478656557056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1115818115115443690144314425344000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-345846319336780712059859735930151 : Int) * 1089666128042425478656557056 + (435785235608570582127734375 : Int) * 1115818115115443690144314425344000) * (1115818115115443690144314425344000 : Int) = (100397761926395564038940264069849 : Int) * 1115818115115443690144314425344000 * 1089666128042425478656557056 := rfl
  have hBridge57 : ((q11EdgeS003G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082E0AtanValue.lo)) = N3.frac (100397761926395564038940264069849) (1115818115115443690144314425344000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1911318169257 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-287705086295 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.hi) - (1 : Rat)) = N3.frac (-287705086295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2231636230230887380288628850688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12020862171456346721881 : Int) * (-287705086295 : Int) * (2231636230230887380288628850688000 : Int) = (-691692637675829863888842693944179 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.hi) - (1 : Rat))) = N3.frac (-691692637675829863888842693944179) (2231636230230887380288628850688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (800067622221 : Int) * (4358664512169701914626228224 : Int) = (1743140942436461070524765625 : Int) * 1014830663839751369 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082E0AtanValue.hi) = N3.frac (1743140942436461070524765625) (4358664512169701914626228224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2231636230230887380288628850688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2231636230230887380288628850688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-691692637675829863888842693944179 : Int) * 4358664512169701914626228224 + (1743140942436461070524765625 : Int) * 2231636230230887380288628850688000) * (2231636230230887380288628850688000 : Int) = (200795524851638204219837306055821 : Int) * 2231636230230887380288628850688000 * 4358664512169701914626228224 := rfl
  have hBridge77 : ((q11EdgeS003G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082E0AtanValue.hi)) = N3.frac (200795524851638204219837306055821) (2231636230230887380288628850688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1115818115115443690144314425344000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (98930556105 : Int) * 1115818115115443690144314425344000 ≤ (100397761926395564038940264069849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354753577130524994211534627405824 rfl
  have hInt80 : (100397761926395564038940264069849 : Int) * 1099511627776 < ((98930556105 : Int)+1) * 1115818115115443690144314425344000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 761064537984918695932779797938175 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082E0AtanValue.lo))) = N3.frac (98930556105) 1099511627776 := root129_rdn_cert (98930556105 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2231636230230887380288628850688000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((98930556598 : Int)-1) * 2231636230230887380288628850688000 < (200795524851638204219837306055821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 988456468805569822810203641348095 rfl
  have hInt84 : (200795524851638204219837306055821 : Int) * 1099511627776 ≤ (98930556598 : Int) * 2231636230230887380288628850688000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1243179761425317557478425209339904 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082E0AtanValue.hi))) = N3.frac (98930556598) 1099511627776 := root129_rup_cert (98930556598 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082E0.g.lo = N3.frac (98930556105) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (98930556105 : Int) * 1099511627776 = (98930556105 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082E0AtanValue.lo))) = q11EdgeS003G015082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082E0.g.hi = N3.frac (49465278299) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (98930556598 : Int) * 549755813888 = (49465278299 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082E0AtanValue.hi))) = q11EdgeS003G015082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082E0.l.lo = N3.frac (955659084421) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (955659084421 : Int) * 1099511627776 = (955659084421 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.lo) = q11EdgeS003G015082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082E0.l.hi = N3.frac (1911318169257) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1911318169257 : Int) * 2199023255552 = (1911318169257 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082E0LogValue.hi) = q11EdgeS003G015082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082E0.a.lo = N3.frac (200016905555) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (200016905555 : Int) * 137438953472 = (200016905555 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G015082E0AtanValue.lo = q11EdgeS003G015082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082E0.a.hi = N3.frac (800067622221) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (800067622221 : Int) * 549755813888 = (800067622221 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G015082E0AtanValue.hi = q11EdgeS003G015082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082E0_exact : edge (q11EdgeS003G015082X) q11EdgeS003G015082Y = q11EdgeS003G015082E0 := by
  rw [q11EdgeS003G015082E0U_exact]
  exact q11EdgeS003G015082E0AtU_exact

end Li2Lean.P0.Q11Data
end
