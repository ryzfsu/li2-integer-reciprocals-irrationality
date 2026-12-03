/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G019.Coordinates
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
def q11EdgeS002G019082P04U : Rat := ((2063920944190390946971 : Rat) / 1257308437913362645000)
def q11EdgeS002G019082P04LogArgument : Rat := ((4307677387944586170344754233936514134074841 : Rat) / 1580824508048140089032503051281396025000000)
def q11EdgeS002G019082P04AtanArgument : Rat := ((2063920944190390946971 : Rat) / 218878331675000000000)
theorem q11EdgeS002G019082P04U_exact : q11EdgeS002G019082X - pinnedEdge 4 = q11EdgeS002G019082P04U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 32 - (24 : Int) * 1257308437913362645000) * (1257308437913362645000 : Int) = (2063920944190390946971 : Int) * 1257308437913362645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G019082X - pinnedEdge 4) = N3.frac (2063920944190390946971) (1257308437913362645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082P04U = N3.frac (2063920944190390946971) (1257308437913362645000) := rfl
  have hInt9 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2063920944190390946971 : Int) * 1257308437913362645000 = (2063920944190390946971 : Int) * 1257308437913362645000 := rfl
  have hBridge12 : (q11EdgeS002G019082X - pinnedEdge 4) = q11EdgeS002G019082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082P04LogArgument_exact : q11EdgeS002G019082P04U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082P04LogArgument := by
  have hBridge1 : q11EdgeS002G019082P04U = N3.frac (2063920944190390946971) (1257308437913362645000) := rfl
  have hInt2 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2063920944190390946971 : Int) * (2063920944190390946971 : Int) * (1580824508048140089032503051281396025000000 : Int) = (4259769663867754862039129233936514134074841 : Int) * 1257308437913362645000 * 1257308437913362645000 := rfl
  have hBridge6 : (q11EdgeS002G019082P04U * q11EdgeS002G019082P04U) = N3.frac (4259769663867754862039129233936514134074841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04U ^ 2) = (q11EdgeS002G019082P04U * q11EdgeS002G019082P04U) := pow_two q11EdgeS002G019082P04U
  have hBridge8 : (q11EdgeS002G019082P04U ^ 2) = N3.frac (4259769663867754862039129233936514134074841) (1580824508048140089032503051281396025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt10 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43775666335000000 : Int) * (43775666335000000 : Int) * (63232980321925603561300122051255841 : Int) = (1916308963073252332225000000000000 : Int) * 251461687582672529 * 251461687582672529 := rfl
  have hBridge14 : (q11EdgeS002G019082Y * q11EdgeS002G019082Y) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G019082Y ^ 2) = (q11EdgeS002G019082Y * q11EdgeS002G019082Y) := pow_two q11EdgeS002G019082Y
  have hBridge16 : (q11EdgeS002G019082Y ^ 2) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := hBridge15.trans hBridge14
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4259769663867754862039129233936514134074841 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 1580824508048140089032503051281396025000000) * (1580824508048140089032503051281396025000000 : Int) = (4307677387944586170344754233936514134074841 : Int) * 1580824508048140089032503051281396025000000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082P04U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (4307677387944586170344754233936514134074841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082P04LogArgument = N3.frac (4307677387944586170344754233936514134074841) (1580824508048140089032503051281396025000000) := rfl
  have hInt23 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4307677387944586170344754233936514134074841 : Int) * 1580824508048140089032503051281396025000000 = (4307677387944586170344754233936514134074841 : Int) * 1580824508048140089032503051281396025000000 := rfl
  have hBridge26 : ((q11EdgeS002G019082P04U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082P04AtanArgument_exact : q11EdgeS002G019082P04U / q11EdgeS002G019082Y = q11EdgeS002G019082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G019082P04U = N3.frac (2063920944190390946971) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2063920944190390946971 : Int) * 251461687582672529 * (218878331675000000000 : Int) = (2063920944190390946971 : Int) * 1257308437913362645000 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082P04U / q11EdgeS002G019082Y) = N3.frac (2063920944190390946971) (218878331675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082P04AtanArgument = N3.frac (2063920944190390946971) (218878331675000000000) := rfl
  have hInt10 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2063920944190390946971 : Int) * 218878331675000000000 = (2063920944190390946971 : Int) * 218878331675000000000 := rfl
  have hBridge13 : (q11EdgeS002G019082P04U / q11EdgeS002G019082Y) = q11EdgeS002G019082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082P04LogK : Int := 2
def q11EdgeS002G019082P04LogDown : Rat := ((749030229579 : Rat) / 1099511627776)
def q11EdgeS002G019082P04LogUp : Rat := ((187257557395 : Rat) / 274877906944)
def q11EdgeS002G019082P04LogY : Rat := ((-350481398197 : Rat) / 1848541857355)
theorem q11EdgeS002G019082P04LogK_exact : logRed q11EdgeS002G019082P04LogArgument = q11EdgeS002G019082P04LogK := by
  have hBridge1 : q11EdgeS002G019082P04LogArgument = N3.frac (4307677387944586170344754233936514134074841) (1580824508048140089032503051281396025000000) := rfl
  have hInt2 : (1580824508048140089032503051281396025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-104450968104042762986321605940443229993239 : Int) * 4307677387944586170344754233936514134074841 + (284624302798957095919354318805089430743518 : Int) * 1580824508048140089032503051281396025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082P04LogArgument.num = (4307677387944586170344754233936514134074841 : Int) ∧ q11EdgeS002G019082P04LogArgument.den = (1580824508048140089032503051281396025000000 : Nat) := N3.canonical hInt2 (-104450968104042762986321605940443229993239) (284624302798957095919354318805089430743518) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4307677387944586170344754233936514134074841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4307677387944586170344754233936514134074841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4307677387944586170344754233936514134074841 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1580824508048140089032503051281396025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1580824508048140089032503051281396025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1580824508048140089032503051281396025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3161649016096280178065006102562792050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4307677387944586170344754233936514134074841 : Int) * 1 * (3161649016096280178065006102562792050000000 : Int) = (4307677387944586170344754233936514134074841 : Int) * 1580824508048140089032503051281396025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082P04LogArgument / pow2z (1 : Int)) = N3.frac (4307677387944586170344754233936514134074841) (3161649016096280178065006102562792050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3161649016096280178065006102562792050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3161649016096280178065006102562792049999999 rfl
  have hInt41 : (4 : Int) * 3161649016096280178065006102562792050000000 < (4307677387944586170344754233936514134074841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276436099448637798774238291558374202224522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G019082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G019082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4307677387944586170344754233936514134074841 : Int) - (Nat.log2 1580824508048140089032503051281396025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G019082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G019082P04LogDown_exact : rdn (q11EdgeS002G019082P04LogArgument / pow2z q11EdgeS002G019082P04LogK) = q11EdgeS002G019082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G019082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P04LogArgument = N3.frac (4307677387944586170344754233936514134074841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6323298032192560356130012205125584100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4307677387944586170344754233936514134074841 : Int) * 1 * (6323298032192560356130012205125584100000000 : Int) = (4307677387944586170344754233936514134074841 : Int) * 1580824508048140089032503051281396025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P04LogArgument / pow2z q11EdgeS002G019082P04LogK) = N3.frac (4307677387944586170344754233936514134074841) (6323298032192560356130012205125584100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6323298032192560356130012205125584100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (749030229579 : Int) * 6323298032192560356130012205125584100000000 ≤ (4307677387944586170344754233936514134074841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3187362754581704880916256850387441818383616 rfl
  have hInt18 : (4307677387944586170344754233936514134074841 : Int) * 1099511627776 < ((749030229579 : Int)+1) * 6323298032192560356130012205125584100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3135935277610855475213755354738142281616383 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082P04LogArgument / pow2z q11EdgeS002G019082P04LogK)) = N3.frac (749030229579) 1099511627776 := root129_rdn_cert (749030229579 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P04LogDown = N3.frac (749030229579) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749030229579 : Int) * 1099511627776 = (749030229579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082P04LogArgument / pow2z q11EdgeS002G019082P04LogK)) = q11EdgeS002G019082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P04LogUp_exact : rup (q11EdgeS002G019082P04LogArgument / pow2z q11EdgeS002G019082P04LogK) = q11EdgeS002G019082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G019082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P04LogArgument = N3.frac (4307677387944586170344754233936514134074841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6323298032192560356130012205125584100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4307677387944586170344754233936514134074841 : Int) * 1 * (6323298032192560356130012205125584100000000 : Int) = (4307677387944586170344754233936514134074841 : Int) * 1580824508048140089032503051281396025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P04LogArgument / pow2z q11EdgeS002G019082P04LogK) = N3.frac (4307677387944586170344754233936514134074841) (6323298032192560356130012205125584100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6323298032192560356130012205125584100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((749030229580 : Int)-1) * 6323298032192560356130012205125584100000000 < (4307677387944586170344754233936514134074841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3187362754581704880916256850387441818383615 rfl
  have hInt18 : (4307677387944586170344754233936514134074841 : Int) * 1099511627776 ≤ (749030229580 : Int) * 6323298032192560356130012205125584100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3135935277610855475213755354738142281616384 rfl
  have hBridge19 : (rup (q11EdgeS002G019082P04LogArgument / pow2z q11EdgeS002G019082P04LogK)) = N3.frac (749030229580) 1099511627776 := root129_rup_cert (749030229580 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P04LogUp = N3.frac (187257557395) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749030229580 : Int) * 274877906944 = (187257557395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082P04LogArgument / pow2z q11EdgeS002G019082P04LogK)) = q11EdgeS002G019082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P04LogY_exact : logCoordinate q11EdgeS002G019082P04LogDown = q11EdgeS002G019082P04LogY := by
  have hBridge1 : q11EdgeS002G019082P04LogDown = N3.frac (749030229579) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((749030229579 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-350481398197 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082P04LogDown - (1 : Rat)) = N3.frac (-350481398197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((749030229579 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1848541857355 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082P04LogDown + (1 : Rat)) = N3.frac (1848541857355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-350481398197 : Int) * 1099511627776 * (1848541857355 : Int) = (-350481398197 : Int) * 1099511627776 * (1848541857355 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082P04LogDown - (1 : Rat)) / (q11EdgeS002G019082P04LogDown + (1 : Rat))) = N3.frac (-350481398197) (1848541857355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082P04LogDown = ((q11EdgeS002G019082P04LogDown - (1 : Rat)) / (q11EdgeS002G019082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082P04LogDown = N3.frac (-350481398197) (1848541857355) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt23 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-350481398197 : Int) * 1848541857355 = (-350481398197 : Int) * 1848541857355 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082P04LogDown = q11EdgeS002G019082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082P04LogH0 : Rat := ((46689040239946480102991382037500765179085274962811788052823132250145080943093942402115021866588673483780593288055830999347716 : Rat) / 46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875)
def q11EdgeS002G019082P04LogH1 : Rat := ((4598942197752171509692146456528326616909317242601816647633787965024212774257422297979223992570546849 : Rat) / 13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875)
def q11EdgeS002G019082P04LogH2 : Rat := ((810894442960162516741992728174539811619818905065449969943667852859367611936 : Rat) / 3950125812711293771344504617790426401829762638006713217031710318277809046875)
def q11EdgeS002G019082P04LogH3 : Rat := ((1189256597019397466886819169052698483526084630829503 : Rat) / 8091897825259468720400690001770677057607773889833125)
def q11EdgeS002G019082P04LogH4 : Rat := ((38693711876667321517213556 : Rat) / 338293592840953843592006475)
def q11EdgeS002G019082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P04LogP1 : Rat := ((122837210482124074850809 : Rat) / 3417106998393473167596025)
def q11EdgeS002G019082P04LogP2 : Rat := ((15088980279029652689452711156528479275607954481 : Rat) / 11676620238469651833190028862583949578077595800625)
def q11EdgeS002G019082P04LogP3 : Rat := ((1853488246495784701110640609068769387949836034008552775187003738025129 : Rat) / 39900260734457512841863683007984105068987501394007204212441518366442515625)
def q11EdgeS002G019082P04LogP4 : Rat := ((227677325860945775533743419169874790710484947821127809582146828514524888384073371200967979361 : Rat) / 136343460193439068844701555077722487931011857559985764657409196056364497431565102880774634750390625)
def q11EdgeS002G019082P04LogP5 : Rat := ((27967247598788147123065955198531251397168325625081277551278733026259478937039849737360392083532858641197602266153049 : Rat) / 465900192012182568999148472979218220465450802527740620168975870090615108379308104536740900445281597314111905382960947265625)
def q11EdgeS002G019082P04LogP6 : Rat := ((3435418679898018748356193498733857376082747036584650841730879568177594476984217334138226198715223051553172470222718143401321077865035466641 : Rat) / 1592030806677691982115237843008652575375663141540342243514469409928807394854810909053426346157008685225817451529130992104657692507554757578369140625)
theorem q11EdgeS002G019082P04LogH6_exact : hsum (q11EdgeS002G019082P04LogY ^ 2) 6 0 = q11EdgeS002G019082P04LogH6 := by
  have hBridge1 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt2 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge6 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge8 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082P04LogH5_exact : hsum (q11EdgeS002G019082P04LogY ^ 2) 5 1 = q11EdgeS002G019082P04LogH5 := by
  have hBridge1 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt2 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge6 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge8 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122837210482124074850809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3417106998393473167596025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH6)) = q11EdgeS002G019082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P04LogY ^ 2) 5 0 q11EdgeS002G019082P04LogH6 q11EdgeS002G019082P04LogH5 q11EdgeS002G019082P04LogH6_exact hBridge32
theorem q11EdgeS002G019082P04LogH4_exact : hsum (q11EdgeS002G019082P04LogY ^ 2) 4 2 = q11EdgeS002G019082P04LogH4 := by
  have hBridge1 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt2 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge6 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge8 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P04LogH4 = N3.frac (38693711876667321517213556) (338293592840953843592006475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37588176982328204843556275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122837210482124074850809 : Int) * (1 : Int) * (37588176982328204843556275 : Int) = (122837210482124074850809 : Int) * 3417106998393473167596025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH5) = N3.frac (122837210482124074850809) (37588176982328204843556275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37588176982328204843556275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338293592840953843592006475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37588176982328204843556275 + (122837210482124074850809 : Int) * 9) * (338293592840953843592006475 : Int) = (38693711876667321517213556 : Int) * 9 * 37588176982328204843556275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH5)) = N3.frac (38693711876667321517213556) (338293592840953843592006475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338293592840953843592006475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338293592840953843592006475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38693711876667321517213556 : Int) * 338293592840953843592006475 = (38693711876667321517213556 : Int) * 338293592840953843592006475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH5)) = q11EdgeS002G019082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P04LogY ^ 2) 4 1 q11EdgeS002G019082P04LogH5 q11EdgeS002G019082P04LogH4 q11EdgeS002G019082P04LogH5_exact hBridge32
theorem q11EdgeS002G019082P04LogH3_exact : hsum (q11EdgeS002G019082P04LogY ^ 2) 3 3 = q11EdgeS002G019082P04LogH3 := by
  have hBridge1 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt2 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge6 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge8 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P04LogH3 = N3.frac (1189256597019397466886819169052698483526084630829503) (8091897825259468720400690001770677057607773889833125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P04LogH4 = N3.frac (38693711876667321517213556) (338293592840953843592006475) := rfl
  have hInt19 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338293592840953843592006475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1155985403608495531485812857395811008229681984261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122837210482124074850809 : Int) * (38693711876667321517213556 : Int) * (1155985403608495531485812857395811008229681984261875 : Int) = (4753027630128847914429473093841067899486092366804 : Int) * 3417106998393473167596025 * 338293592840953843592006475 := rfl
  have hBridge23 : ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH4) = N3.frac (4753027630128847914429473093841067899486092366804) (1155985403608495531485812857395811008229681984261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1155985403608495531485812857395811008229681984261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8091897825259468720400690001770677057607773889833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1155985403608495531485812857395811008229681984261875 + (4753027630128847914429473093841067899486092366804 : Int) * 7) * (8091897825259468720400690001770677057607773889833125 : Int) = (1189256597019397466886819169052698483526084630829503 : Int) * 7 * 1155985403608495531485812857395811008229681984261875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH4)) = N3.frac (1189256597019397466886819169052698483526084630829503) (8091897825259468720400690001770677057607773889833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8091897825259468720400690001770677057607773889833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8091897825259468720400690001770677057607773889833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1189256597019397466886819169052698483526084630829503 : Int) * 8091897825259468720400690001770677057607773889833125 = (1189256597019397466886819169052698483526084630829503 : Int) * 8091897825259468720400690001770677057607773889833125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH4)) = q11EdgeS002G019082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P04LogY ^ 2) 3 2 q11EdgeS002G019082P04LogH4 q11EdgeS002G019082P04LogH3 q11EdgeS002G019082P04LogH4_exact hBridge32
theorem q11EdgeS002G019082P04LogH2_exact : hsum (q11EdgeS002G019082P04LogY ^ 2) 2 4 = q11EdgeS002G019082P04LogH2 := by
  have hBridge1 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt2 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge6 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge8 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P04LogH2 = N3.frac (810894442960162516741992728174539811619818905065449969943667852859367611936) (3950125812711293771344504617790426401829762638006713217031710318277809046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P04LogH3 = N3.frac (1189256597019397466886819169052698483526084630829503) (8091897825259468720400690001770677057607773889833125) := rfl
  have hInt19 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8091897825259468720400690001770677057607773889833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3950125812711293771344504617790426401829762638006713217031710318277809046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122837210482124074850809 : Int) * (1189256597019397466886819169052698483526084630829503 : Int) * (3950125812711293771344504617790426401829762638006713217031710318277809046875 : Int) = (20869280417903762473091804616454531253866377464107326537325789203805802561 : Int) * 3417106998393473167596025 * 8091897825259468720400690001770677057607773889833125 := rfl
  have hBridge23 : ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH3) = N3.frac (20869280417903762473091804616454531253866377464107326537325789203805802561) (3950125812711293771344504617790426401829762638006713217031710318277809046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3950125812711293771344504617790426401829762638006713217031710318277809046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3950125812711293771344504617790426401829762638006713217031710318277809046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3950125812711293771344504617790426401829762638006713217031710318277809046875 + (20869280417903762473091804616454531253866377464107326537325789203805802561 : Int) * 5) * (3950125812711293771344504617790426401829762638006713217031710318277809046875 : Int) = (810894442960162516741992728174539811619818905065449969943667852859367611936 : Int) * 5 * 3950125812711293771344504617790426401829762638006713217031710318277809046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH3)) = N3.frac (810894442960162516741992728174539811619818905065449969943667852859367611936) (3950125812711293771344504617790426401829762638006713217031710318277809046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3950125812711293771344504617790426401829762638006713217031710318277809046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3950125812711293771344504617790426401829762638006713217031710318277809046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (810894442960162516741992728174539811619818905065449969943667852859367611936 : Int) * 3950125812711293771344504617790426401829762638006713217031710318277809046875 = (810894442960162516741992728174539811619818905065449969943667852859367611936 : Int) * 3950125812711293771344504617790426401829762638006713217031710318277809046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH3)) = q11EdgeS002G019082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P04LogY ^ 2) 2 3 q11EdgeS002G019082P04LogH3 q11EdgeS002G019082P04LogH2 q11EdgeS002G019082P04LogH3_exact hBridge32
theorem q11EdgeS002G019082P04LogH1_exact : hsum (q11EdgeS002G019082P04LogY ^ 2) 1 5 = q11EdgeS002G019082P04LogH1 := by
  have hBridge1 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt2 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge6 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge8 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P04LogH1 = N3.frac (4598942197752171509692146456528326616909317242601816647633787965024212774257422297979223992570546849) (13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P04LogH2 = N3.frac (810894442960162516741992728174539811619818905065449969943667852859367611936) (3950125812711293771344504617790426401829762638006713217031710318277809046875) := rfl
  have hInt19 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3950125812711293771344504617790426401829762638006713217031710318277809046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122837210482124074850809 : Int) * (810894442960162516741992728174539811619818905065449969943667852859367611936 : Int) * (13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 : Int) = (99608011368682237816995138963484515185925943122286413939284495164184359015773902913661045807656224 : Int) * 3417106998393473167596025 * 3950125812711293771344504617790426401829762638006713217031710318277809046875 := rfl
  have hBridge23 : ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH2) = N3.frac (99608011368682237816995138963484515185925943122286413939284495164184359015773902913661045807656224) (13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 + (99608011368682237816995138963484515185925943122286413939284495164184359015773902913661045807656224 : Int) * 3) * (13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 : Int) = (4598942197752171509692146456528326616909317242601816647633787965024212774257422297979223992570546849 : Int) * 3 * 13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH2)) = N3.frac (4598942197752171509692146456528326616909317242601816647633787965024212774257422297979223992570546849) (13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4598942197752171509692146456528326616909317242601816647633787965024212774257422297979223992570546849 : Int) * 13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 = (4598942197752171509692146456528326616909317242601816647633787965024212774257422297979223992570546849 : Int) * 13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH2)) = q11EdgeS002G019082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P04LogY ^ 2) 1 4 q11EdgeS002G019082P04LogH2 q11EdgeS002G019082P04LogH1 q11EdgeS002G019082P04LogH2_exact hBridge32
theorem q11EdgeS002G019082P04LogH0_exact : hsum (q11EdgeS002G019082P04LogY ^ 2) 0 6 = q11EdgeS002G019082P04LogH0 := by
  have hBridge1 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt2 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge6 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge8 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P04LogH0 = N3.frac (46689040239946480102991382037500765179085274962811788052823132250145080943093942402115021866588673483780593288055830999347716) (46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P04LogH1 = N3.frac (4598942197752171509692146456528326616909317242601816647633787965024212774257422297979223992570546849) (13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875) := rfl
  have hInt19 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122837210482124074850809 : Int) * (4598942197752171509692146456528326616909317242601816647633787965024212774257422297979223992570546849 : Int) * (46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 : Int) = (564921230740405772075683212558161353005645512565466656094521111174185213542440052977672722505795349683514655142697220050841 : Int) * 3417106998393473167596025 * 13498002559150467815625453952694526305170173898438590701083510409580085245724945185196688840288671875 := rfl
  have hBridge23 : ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH1) = N3.frac (564921230740405772075683212558161353005645512565466656094521111174185213542440052977672722505795349683514655142697220050841) (46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 + (564921230740405772075683212558161353005645512565466656094521111174185213542440052977672722505795349683514655142697220050841 : Int) * 1) * (46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 : Int) = (46689040239946480102991382037500765179085274962811788052823132250145080943093942402115021866588673483780593288055830999347716 : Int) * 1 * 46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH1)) = N3.frac (46689040239946480102991382037500765179085274962811788052823132250145080943093942402115021866588673483780593288055830999347716) (46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46689040239946480102991382037500765179085274962811788052823132250145080943093942402115021866588673483780593288055830999347716 : Int) * 46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 = (46689040239946480102991382037500765179085274962811788052823132250145080943093942402115021866588673483780593288055830999347716 : Int) * 46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P04LogY ^ 2) * q11EdgeS002G019082P04LogH1)) = q11EdgeS002G019082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P04LogY ^ 2) 0 5 q11EdgeS002G019082P04LogH1 q11EdgeS002G019082P04LogH0 q11EdgeS002G019082P04LogH1_exact hBridge32
theorem q11EdgeS002G019082P04LogP0_exact : (q11EdgeS002G019082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P04LogP0 := by
  have hBridge1 : q11EdgeS002G019082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082P04LogP1_exact : (q11EdgeS002G019082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P04LogP1 := by
  have hBridge1 : q11EdgeS002G019082P04LogP1 = N3.frac (122837210482124074850809) (3417106998393473167596025) := rfl
  have hBridge2 : q11EdgeS002G019082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt4 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge8 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge10 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122837210482124074850809 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1 * 3417106998393473167596025 := rfl
  have hBridge15 : (q11EdgeS002G019082P04LogP0 * (q11EdgeS002G019082P04LogY ^ 2)) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122837210482124074850809 : Int) * 3417106998393473167596025 = (122837210482124074850809 : Int) * 3417106998393473167596025 := rfl
  have hBridge19 : (q11EdgeS002G019082P04LogP0 * (q11EdgeS002G019082P04LogY ^ 2)) = q11EdgeS002G019082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P04LogY ^ 2) 0 q11EdgeS002G019082P04LogP0 q11EdgeS002G019082P04LogP1 q11EdgeS002G019082P04LogP0_exact hBridge19
theorem q11EdgeS002G019082P04LogP2_exact : (q11EdgeS002G019082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P04LogP2 := by
  have hBridge1 : q11EdgeS002G019082P04LogP2 = N3.frac (15088980279029652689452711156528479275607954481) (11676620238469651833190028862583949578077595800625) := rfl
  have hBridge2 : q11EdgeS002G019082P04LogP1 = N3.frac (122837210482124074850809) (3417106998393473167596025) := rfl
  have hBridge3 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt4 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge8 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge10 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge9.trans hBridge8
  have hInt11 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11676620238469651833190028862583949578077595800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122837210482124074850809 : Int) * (122837210482124074850809 : Int) * (11676620238469651833190028862583949578077595800625 : Int) = (15088980279029652689452711156528479275607954481 : Int) * 3417106998393473167596025 * 3417106998393473167596025 := rfl
  have hBridge15 : (q11EdgeS002G019082P04LogP1 * (q11EdgeS002G019082P04LogY ^ 2)) = N3.frac (15088980279029652689452711156528479275607954481) (11676620238469651833190028862583949578077595800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11676620238469651833190028862583949578077595800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11676620238469651833190028862583949578077595800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15088980279029652689452711156528479275607954481 : Int) * 11676620238469651833190028862583949578077595800625 = (15088980279029652689452711156528479275607954481 : Int) * 11676620238469651833190028862583949578077595800625 := rfl
  have hBridge19 : (q11EdgeS002G019082P04LogP1 * (q11EdgeS002G019082P04LogY ^ 2)) = q11EdgeS002G019082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P04LogY ^ 2) 1 q11EdgeS002G019082P04LogP1 q11EdgeS002G019082P04LogP2 q11EdgeS002G019082P04LogP1_exact hBridge19
theorem q11EdgeS002G019082P04LogP3_exact : (q11EdgeS002G019082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P04LogP3 := by
  have hBridge1 : q11EdgeS002G019082P04LogP3 = N3.frac (1853488246495784701110640609068769387949836034008552775187003738025129) (39900260734457512841863683007984105068987501394007204212441518366442515625) := rfl
  have hBridge2 : q11EdgeS002G019082P04LogP2 = N3.frac (15088980279029652689452711156528479275607954481) (11676620238469651833190028862583949578077595800625) := rfl
  have hBridge3 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt4 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge8 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge10 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge9.trans hBridge8
  have hInt11 : (11676620238469651833190028862583949578077595800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39900260734457512841863683007984105068987501394007204212441518366442515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15088980279029652689452711156528479275607954481 : Int) * (122837210482124074850809 : Int) * (39900260734457512841863683007984105068987501394007204212441518366442515625 : Int) = (1853488246495784701110640609068769387949836034008552775187003738025129 : Int) * 11676620238469651833190028862583949578077595800625 * 3417106998393473167596025 := rfl
  have hBridge15 : (q11EdgeS002G019082P04LogP2 * (q11EdgeS002G019082P04LogY ^ 2)) = N3.frac (1853488246495784701110640609068769387949836034008552775187003738025129) (39900260734457512841863683007984105068987501394007204212441518366442515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39900260734457512841863683007984105068987501394007204212441518366442515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39900260734457512841863683007984105068987501394007204212441518366442515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1853488246495784701110640609068769387949836034008552775187003738025129 : Int) * 39900260734457512841863683007984105068987501394007204212441518366442515625 = (1853488246495784701110640609068769387949836034008552775187003738025129 : Int) * 39900260734457512841863683007984105068987501394007204212441518366442515625 := rfl
  have hBridge19 : (q11EdgeS002G019082P04LogP2 * (q11EdgeS002G019082P04LogY ^ 2)) = q11EdgeS002G019082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P04LogY ^ 2) 2 q11EdgeS002G019082P04LogP2 q11EdgeS002G019082P04LogP3 q11EdgeS002G019082P04LogP2_exact hBridge19
theorem q11EdgeS002G019082P04LogP4_exact : (q11EdgeS002G019082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P04LogP4 := by
  have hBridge1 : q11EdgeS002G019082P04LogP4 = N3.frac (227677325860945775533743419169874790710484947821127809582146828514524888384073371200967979361) (136343460193439068844701555077722487931011857559985764657409196056364497431565102880774634750390625) := rfl
  have hBridge2 : q11EdgeS002G019082P04LogP3 = N3.frac (1853488246495784701110640609068769387949836034008552775187003738025129) (39900260734457512841863683007984105068987501394007204212441518366442515625) := rfl
  have hBridge3 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt4 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge8 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge10 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge9.trans hBridge8
  have hInt11 : (39900260734457512841863683007984105068987501394007204212441518366442515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136343460193439068844701555077722487931011857559985764657409196056364497431565102880774634750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1853488246495784701110640609068769387949836034008552775187003738025129 : Int) * (122837210482124074850809 : Int) * (136343460193439068844701555077722487931011857559985764657409196056364497431565102880774634750390625 : Int) = (227677325860945775533743419169874790710484947821127809582146828514524888384073371200967979361 : Int) * 39900260734457512841863683007984105068987501394007204212441518366442515625 * 3417106998393473167596025 := rfl
  have hBridge15 : (q11EdgeS002G019082P04LogP3 * (q11EdgeS002G019082P04LogY ^ 2)) = N3.frac (227677325860945775533743419169874790710484947821127809582146828514524888384073371200967979361) (136343460193439068844701555077722487931011857559985764657409196056364497431565102880774634750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136343460193439068844701555077722487931011857559985764657409196056364497431565102880774634750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136343460193439068844701555077722487931011857559985764657409196056364497431565102880774634750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227677325860945775533743419169874790710484947821127809582146828514524888384073371200967979361 : Int) * 136343460193439068844701555077722487931011857559985764657409196056364497431565102880774634750390625 = (227677325860945775533743419169874790710484947821127809582146828514524888384073371200967979361 : Int) * 136343460193439068844701555077722487931011857559985764657409196056364497431565102880774634750390625 := rfl
  have hBridge19 : (q11EdgeS002G019082P04LogP3 * (q11EdgeS002G019082P04LogY ^ 2)) = q11EdgeS002G019082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P04LogY ^ 2) 3 q11EdgeS002G019082P04LogP3 q11EdgeS002G019082P04LogP4 q11EdgeS002G019082P04LogP3_exact hBridge19
theorem q11EdgeS002G019082P04LogP5_exact : (q11EdgeS002G019082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P04LogP5 := by
  have hBridge1 : q11EdgeS002G019082P04LogP5 = N3.frac (27967247598788147123065955198531251397168325625081277551278733026259478937039849737360392083532858641197602266153049) (465900192012182568999148472979218220465450802527740620168975870090615108379308104536740900445281597314111905382960947265625) := rfl
  have hBridge2 : q11EdgeS002G019082P04LogP4 = N3.frac (227677325860945775533743419169874790710484947821127809582146828514524888384073371200967979361) (136343460193439068844701555077722487931011857559985764657409196056364497431565102880774634750390625) := rfl
  have hBridge3 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt4 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge8 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge10 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge9.trans hBridge8
  have hInt11 : (136343460193439068844701555077722487931011857559985764657409196056364497431565102880774634750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (465900192012182568999148472979218220465450802527740620168975870090615108379308104536740900445281597314111905382960947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227677325860945775533743419169874790710484947821127809582146828514524888384073371200967979361 : Int) * (122837210482124074850809 : Int) * (465900192012182568999148472979218220465450802527740620168975870090615108379308104536740900445281597314111905382960947265625 : Int) = (27967247598788147123065955198531251397168325625081277551278733026259478937039849737360392083532858641197602266153049 : Int) * 136343460193439068844701555077722487931011857559985764657409196056364497431565102880774634750390625 * 3417106998393473167596025 := rfl
  have hBridge15 : (q11EdgeS002G019082P04LogP4 * (q11EdgeS002G019082P04LogY ^ 2)) = N3.frac (27967247598788147123065955198531251397168325625081277551278733026259478937039849737360392083532858641197602266153049) (465900192012182568999148472979218220465450802527740620168975870090615108379308104536740900445281597314111905382960947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (465900192012182568999148472979218220465450802527740620168975870090615108379308104536740900445281597314111905382960947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (465900192012182568999148472979218220465450802527740620168975870090615108379308104536740900445281597314111905382960947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27967247598788147123065955198531251397168325625081277551278733026259478937039849737360392083532858641197602266153049 : Int) * 465900192012182568999148472979218220465450802527740620168975870090615108379308104536740900445281597314111905382960947265625 = (27967247598788147123065955198531251397168325625081277551278733026259478937039849737360392083532858641197602266153049 : Int) * 465900192012182568999148472979218220465450802527740620168975870090615108379308104536740900445281597314111905382960947265625 := rfl
  have hBridge19 : (q11EdgeS002G019082P04LogP4 * (q11EdgeS002G019082P04LogY ^ 2)) = q11EdgeS002G019082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P04LogY ^ 2) 4 q11EdgeS002G019082P04LogP4 q11EdgeS002G019082P04LogP5 q11EdgeS002G019082P04LogP4_exact hBridge19
theorem q11EdgeS002G019082P04LogP6_exact : (q11EdgeS002G019082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P04LogP6 := by
  have hBridge1 : q11EdgeS002G019082P04LogP6 = N3.frac (3435418679898018748356193498733857376082747036584650841730879568177594476984217334138226198715223051553172470222718143401321077865035466641) (1592030806677691982115237843008652575375663141540342243514469409928807394854810909053426346157008685225817451529130992104657692507554757578369140625) := rfl
  have hBridge2 : q11EdgeS002G019082P04LogP5 = N3.frac (27967247598788147123065955198531251397168325625081277551278733026259478937039849737360392083532858641197602266153049) (465900192012182568999148472979218220465450802527740620168975870090615108379308104536740900445281597314111905382960947265625) := rfl
  have hBridge3 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hInt4 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge8 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge10 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge9.trans hBridge8
  have hInt11 : (465900192012182568999148472979218220465450802527740620168975870090615108379308104536740900445281597314111905382960947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1592030806677691982115237843008652575375663141540342243514469409928807394854810909053426346157008685225817451529130992104657692507554757578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27967247598788147123065955198531251397168325625081277551278733026259478937039849737360392083532858641197602266153049 : Int) * (122837210482124074850809 : Int) * (1592030806677691982115237843008652575375663141540342243514469409928807394854810909053426346157008685225817451529130992104657692507554757578369140625 : Int) = (3435418679898018748356193498733857376082747036584650841730879568177594476984217334138226198715223051553172470222718143401321077865035466641 : Int) * 465900192012182568999148472979218220465450802527740620168975870090615108379308104536740900445281597314111905382960947265625 * 3417106998393473167596025 := rfl
  have hBridge15 : (q11EdgeS002G019082P04LogP5 * (q11EdgeS002G019082P04LogY ^ 2)) = N3.frac (3435418679898018748356193498733857376082747036584650841730879568177594476984217334138226198715223051553172470222718143401321077865035466641) (1592030806677691982115237843008652575375663141540342243514469409928807394854810909053426346157008685225817451529130992104657692507554757578369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1592030806677691982115237843008652575375663141540342243514469409928807394854810909053426346157008685225817451529130992104657692507554757578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1592030806677691982115237843008652575375663141540342243514469409928807394854810909053426346157008685225817451529130992104657692507554757578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3435418679898018748356193498733857376082747036584650841730879568177594476984217334138226198715223051553172470222718143401321077865035466641 : Int) * 1592030806677691982115237843008652575375663141540342243514469409928807394854810909053426346157008685225817451529130992104657692507554757578369140625 = (3435418679898018748356193498733857376082747036584650841730879568177594476984217334138226198715223051553172470222718143401321077865035466641 : Int) * 1592030806677691982115237843008652575375663141540342243514469409928807394854810909053426346157008685225817451529130992104657692507554757578369140625 := rfl
  have hBridge19 : (q11EdgeS002G019082P04LogP5 * (q11EdgeS002G019082P04LogY ^ 2)) = q11EdgeS002G019082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P04LogY ^ 2) 5 q11EdgeS002G019082P04LogP5 q11EdgeS002G019082P04LogP6 q11EdgeS002G019082P04LogP5_exact hBridge19
def q11EdgeS002G019082P04LogPositive : QI := ⟨((275551994847 : Rat) / 274877906944), ((1102207981257 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P04LogPositive_exact : logPos q11EdgeS002G019082P04LogArgument q11EdgeS002G019082P04LogK = q11EdgeS002G019082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082P04LogArgument q11EdgeS002G019082P04LogK q11EdgeS002G019082P04LogDown q11EdgeS002G019082P04LogUp q11EdgeS002G019082P04LogY q11EdgeS002G019082P04LogH0 q11EdgeS002G019082P04LogP6 q11EdgeS002G019082P04LogPositive
    q11EdgeS002G019082P04LogDown_exact q11EdgeS002G019082P04LogUp_exact q11EdgeS002G019082P04LogY_exact q11EdgeS002G019082P04LogH0_exact q11EdgeS002G019082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P04LogDown = N3.frac (749030229579) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082P04LogUp = N3.frac (187257557395) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G019082P04LogY = N3.frac (-350481398197) (1848541857355) := rfl
  have hBridge7 : q11EdgeS002G019082P04LogH0 = N3.frac (46689040239946480102991382037500765179085274962811788052823132250145080943093942402115021866588673483780593288055830999347716) (46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875) := rfl
  have hBridge8 : q11EdgeS002G019082P04LogP6 = N3.frac (3435418679898018748356193498733857376082747036584650841730879568177594476984217334138226198715223051553172470222718143401321077865035466641) (1592030806677691982115237843008652575375663141540342243514469409928807394854810909053426346157008685225817451529130992104657692507554757578369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (749030229579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749030229578 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1848541857355 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1848541857354 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-350481398197 : Int) * 1 < (0 : Int) * 1848541857355 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350481398196 rfl
  have hBridge16 : q11EdgeS002G019082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G019082P04LogY) = N3.frac (350481398197) (1848541857355) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-350481398197) (1848541857355))
  have hInt18 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-350481398197 : Int) * (46689040239946480102991382037500765179085274962811788052823132250145080943093942402115021866588673483780593288055830999347716 : Int) * (85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625 : Int) = (-16363640103772438718945060138744658867423178270460472655307071484175890725037304324214257673819227081278921337172001228450123298658468052 : Int) * 1848541857355 * 46124119009206074330915698824942603826079629450246321396728611138970895729551502349137349144082878134097078632913133779296875 := rfl
  have hBridge22 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogH0) = N3.frac (-16363640103772438718945060138744658867423178270460472655307071484175890725037304324214257673819227081278921337172001228450123298658468052) (85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16363640103772438718945060138744658867423178270460472655307071484175890725037304324214257673819227081278921337172001228450123298658468052 : Int) * (85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625 : Int) = (-32727280207544877437890120277489317734846356540920945310614142968351781450074608648428515347638454162557842674344002456900246597316936104 : Int) * 1 * 85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogH0)) = N3.frac (-32727280207544877437890120277489317734846356540920945310614142968351781450074608648428515347638454162557842674344002456900246597316936104) (85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1592030806677691982115237843008652575375663141540342243514469409928807394854810909053426346157008685225817451529130992104657692507554757578369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2942935584342359673463893203962798533020832480527798506488604985847128500004971028378936722851768001438199139447832489034237771454403738943285253182752685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350481398197 : Int) * (3435418679898018748356193498733857376082747036584650841730879568177594476984217334138226198715223051553172470222718143401321077865035466641 : Int) * (2942935584342359673463893203962798533020832480527798506488604985847128500004971028378936722851768001438199139447832489034237771454403738943285253182752685546875 : Int) = (1204050342322749588293998592820923682352662848150846738558891626645502899501493427170489458191167740137080899854746602893134960667064738007332031046277 : Int) * 1848541857355 * 1592030806677691982115237843008652575375663141540342243514469409928807394854810909053426346157008685225817451529130992104657692507554757578369140625 := rfl
  have hBridge32 : ((-q11EdgeS002G019082P04LogY) * q11EdgeS002G019082P04LogP6) = N3.frac (1204050342322749588293998592820923682352662848150846738558891626645502899501493427170489458191167740137080899854746602893134960667064738007332031046277) (2942935584342359673463893203962798533020832480527798506488604985847128500004971028378936722851768001438199139447832489034237771454403738943285253182752685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1848541857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-350481398197 : Int) * (-350481398197 : Int) * (3417106998393473167596025 : Int) = (122837210482124074850809 : Int) * 1848541857355 * 1848541857355 := rfl
  have hBridge37 : (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) = N3.frac (122837210482124074850809) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G019082P04LogY ^ 2) = (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogY) := pow_two q11EdgeS002G019082P04LogY
  have hBridge39 : (q11EdgeS002G019082P04LogY ^ 2) = N3.frac (122837210482124074850809) (3417106998393473167596025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3417106998393473167596025 - (122837210482124074850809 : Int) * 1) * (3417106998393473167596025 : Int) = (3294269787911349092745216 : Int) * 1 * 3417106998393473167596025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G019082P04LogY ^ 2)) = N3.frac (3294269787911349092745216) (3417106998393473167596025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2942935584342359673463893203962798533020832480527798506488604985847128500004971028378936722851768001438199139447832489034237771454403738943285253182752685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3417106998393473167596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2837143755763637188533746104294190535794458225885025023164589320913083919328049750330632110197935494936408315768925625867400145315843228970089919283200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3294269787911349092745216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1204050342322749588293998592820923682352662848150846738558891626645502899501493427170489458191167740137080899854746602893134960667064738007332031046277 : Int) * 3417106998393473167596025 * (2837143755763637188533746104294190535794458225885025023164589320913083919328049750330632110197935494936408315768925625867400145315843228970089919283200000000000 : Int) = (1204050342322749588293998592820923682352662848150846738558891626645502899501493427170489458191167740137080899854746602893134960667064738007332031046277 : Int) * 2942935584342359673463893203962798533020832480527798506488604985847128500004971028378936722851768001438199139447832489034237771454403738943285253182752685546875 * (3294269787911349092745216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G019082P04LogY) * q11EdgeS002G019082P04LogP6) / ((1 : Rat) - (q11EdgeS002G019082P04LogY ^ 2))) = N3.frac (1204050342322749588293998592820923682352662848150846738558891626645502899501493427170489458191167740137080899854746602893134960667064738007332031046277) (2837143755763637188533746104294190535794458225885025023164589320913083919328049750330632110197935494936408315768925625867400145315843228970089919283200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2837143755763637188533746104294190535794458225885025023164589320913083919328049750330632110197935494936408315768925625867400145315843228970089919283200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1418571877881818594266873052147095267897229112942512511582294660456541959664024875165316055098967747468204157884462812933700072657921614485044959641600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1204050342322749588293998592820923682352662848150846738558891626645502899501493427170489458191167740137080899854746602893134960667064738007332031046277 : Int) * (1418571877881818594266873052147095267897229112942512511582294660456541959664024875165316055098967747468204157884462812933700072657921614485044959641600000000000 : Int) = (1204050342322749588293998592820923682352662848150846738558891626645502899501493427170489458191167740137080899854746602893134960667064738007332031046277 : Int) * 1 * 2837143755763637188533746104294190535794458225885025023164589320913083919328049750330632110197935494936408315768925625867400145315843228970089919283200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G019082P04LogY) * q11EdgeS002G019082P04LogP6) / ((1 : Rat) - (q11EdgeS002G019082P04LogY ^ 2)))) = N3.frac (1204050342322749588293998592820923682352662848150846738558891626645502899501493427170489458191167740137080899854746602893134960667064738007332031046277) (1418571877881818594266873052147095267897229112942512511582294660456541959664024875165316055098967747468204157884462812933700072657921614485044959641600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G019082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G019082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G019082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G019082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((187257557395 : Int) * 1099511627776 - (749030229579 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G019082P04LogUp - q11EdgeS002G019082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749030229579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (749030229579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (749030229579 : Int) = (1 : Int) * 1099511627776 * (749030229579 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G019082P04LogUp - q11EdgeS002G019082P04LogDown) / q11EdgeS002G019082P04LogDown) = N3.frac (1) (749030229579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1418571877881818594266873052147095267897229112942512511582294660456541959664024875165316055098967747468204157884462812933700072657921614485044959641600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9362574394020002722161362144170828768121712145420582576443144759013176933782564176091085963653187133290147442037454565362420479542282655601296733634560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32727280207544877437890120277489317734846356540920945310614142968351781450074608648428515347638454162557842674344002456900246597316936104 : Int) * 1418571877881818594266873052147095267897229112942512511582294660456541959664024875165316055098967747468204157884462812933700072657921614485044959641600000000000 - (1204050342322749588293998592820923682352662848150846738558891626645502899501493427170489458191167740137080899854746602893134960667064738007332031046277 : Int) * 85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625) * (9362574394020002722161362144170828768121712145420582576443144759013176933782564176091085963653187133290147442037454565362420479542282655601296733634560000000000 : Int) = (-3593749688887537469844276639585301596770197339189138214142366087293637107719253873169128026928251610549185811592306469520234767745906969628592049877343252361377 : Int) * 85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625 * 1418571877881818594266873052147095267897229112942512511582294660456541959664024875165316055098967747468204157884462812933700072657921614485044959641600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P04LogY) * q11EdgeS002G019082P04LogP6) / ((1 : Rat) - (q11EdgeS002G019082P04LogY ^ 2))))) = N3.frac (-3593749688887537469844276639585301596770197339189138214142366087293637107719253873169128026928251610549185811592306469520234767745906969628592049877343252361377) (9362574394020002722161362144170828768121712145420582576443144759013176933782564176091085963653187133290147442037454565362420479542282655601296733634560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G019082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9362574394020002722161362144170828768121712145420582576443144759013176933782564176091085963653187133290147442037454565362420479542282655601296733634560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (457156952833007945418035260945841248443442975850614383615387927686190279969851766410697556819003277992682980568235086199336937477650520293032067072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3593749688887537469844276639585301596770197339189138214142366087293637107719253873169128026928251610549185811592306469520234767745906969628592049877343252361377 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 9362574394020002722161362144170828768121712145420582576443144759013176933782564176091085963653187133290147442037454565362420479542282655601296733634560000000000) * (457156952833007945418035260945841248443442975850614383615387927686190279969851766410697556819003277992682980568235086199336937477650520293032067072000000000000000000000 : Int) = (458278046831438928860893071693939336847779812328778776653403533863457067190132755176664146793031851335067031295378582252752306543063204574220213910983919537260413105923 : Int) * 9362574394020002722161362144170828768121712145420582576443144759013176933782564176091085963653187133290147442037454565362420479542282655601296733634560000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P04LogY) * q11EdgeS002G019082P04LogP6) / ((1 : Rat) - (q11EdgeS002G019082P04LogY ^ 2))))) + ((q11EdgeS002G019082P04LogK : Rat) * L2.lo)) = N3.frac (458278046831438928860893071693939336847779812328778776653403533863457067190132755176664146793031851335067031295378582252752306543063204574220213910983919537260413105923) (457156952833007945418035260945841248443442975850614383615387927686190279969851766410697556819003277992682980568235086199336937477650520293032067072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1418571877881818594266873052147095267897229112942512511582294660456541959664024875165316055098967747468204157884462812933700072657921614485044959641600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (46812871970100013610806810720854143840608560727102912882215723795065884668912820880455429818265935666450737210187272826812102397711413278006483668172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32727280207544877437890120277489317734846356540920945310614142968351781450074608648428515347638454162557842674344002456900246597316936104 : Int) * 1418571877881818594266873052147095267897229112942512511582294660456541959664024875165316055098967747468204157884462812933700072657921614485044959641600000000000 + (1204050342322749588293998592820923682352662848150846738558891626645502899501493427170489458191167740137080899854746602893134960667064738007332031046277 : Int) * 85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625) * (46812871970100013610806810720854143840608560727102912882215723795065884668912820880455429818265935666450737210187272826812102397711413278006483668172800000000000 : Int) = (-17968748364970364755919910370522600857670023660669943092755945691581338179993077998747073941388953812128858208914192957187898047782627444116687540902802212752603 : Int) * 85262364622140858987619094803787191877931167612088492516964984655702801615193171913605001068804083054057930491964728550755035958447265625 * 1418571877881818594266873052147095267897229112942512511582294660456541959664024875165316055098967747468204157884462812933700072657921614485044959641600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P04LogY) * q11EdgeS002G019082P04LogP6) / ((1 : Rat) - (q11EdgeS002G019082P04LogY ^ 2))))) = N3.frac (-17968748364970364755919910370522600857670023660669943092755945691581338179993077998747073941388953812128858208914192957187898047782627444116687540902802212752603) (46812871970100013610806810720854143840608560727102912882215723795065884668912820880455429818265935666450737210187272826812102397711413278006483668172800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (46812871970100013610806810720854143840608560727102912882215723795065884668912820880455429818265935666450737210187272826812102397711413278006483668172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749030229579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (46812871970100013610806810720854143840608560727102912882215723795065884668912820880455429818265935666450737210187272826812102397711413278006483668172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17968748364970364755919910370522600857670023660669943092755945691581338179993077998747073941388953812128858208914192957187898047782627444116687540902802212752603 : Int) * 749030229579 + (1 : Int) * 46812871970100013610806810720854143840608560727102912882215723795065884668912820880455429818265935666450737210187272826812102397711413278006483668172800000000000) * (46812871970100013610806810720854143840608560727102912882215723795065884668912820880455429818265935666450737210187272826812102397711413278006483668172800000000000 : Int) = (-17968748364907866781710763083165643557431109181555806996494311218686480736277086898530270843773348185751888210825924735482950045664481676769686364019602212752603 : Int) * 46812871970100013610806810720854143840608560727102912882215723795065884668912820880455429818265935666450737210187272826812102397711413278006483668172800000000000 * 749030229579 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P04LogY) * q11EdgeS002G019082P04LogP6) / ((1 : Rat) - (q11EdgeS002G019082P04LogY ^ 2))))) + ((q11EdgeS002G019082P04LogUp - q11EdgeS002G019082P04LogDown) / q11EdgeS002G019082P04LogDown)) = N3.frac (-17968748364907866781710763083165643557431109181555806996494311218686480736277086898530270843773348185751888210825924735482950045664481676769686364019602212752603) (46812871970100013610806810720854143840608560727102912882215723795065884668912820880455429818265935666450737210187272826812102397711413278006483668172800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G019082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (46812871970100013610806810720854143840608560727102912882215723795065884668912820880455429818265935666450737210187272826812102397711413278006483668172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (457156952833007945418035260945841248443442975850614383615387927686190279969851766410697556819003277992682980568235086199336937477650520293032067072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17968748364907866781710763083165643557431109181555806996494311218686480736277086898530270843773348185751888210825924735482950045664481676769686364019602212752603 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 46812871970100013610806810720854143840608560727102912882215723795065884668912820880455429818265935666450737210187272826812102397711413278006483668172800000000000) * (457156952833007945418035260945841248443442975850614383615387927686190279969851766410697556819003277992682980568235086199336937477650520293032067072000000000000000000000 : Int) = (458278047608097332841403285157816919402872499202134170812570880926307756917511797314413180584103487162752106556825256895829701733350584623311015572727443713142199896317 : Int) * 46812871970100013610806810720854143840608560727102912882215723795065884668912820880455429818265935666450737210187272826812102397711413278006483668172800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P04LogY) * q11EdgeS002G019082P04LogP6) / ((1 : Rat) - (q11EdgeS002G019082P04LogY ^ 2))))) + ((q11EdgeS002G019082P04LogUp - q11EdgeS002G019082P04LogDown) / q11EdgeS002G019082P04LogDown)) + ((q11EdgeS002G019082P04LogK : Rat) * L2.hi)) = N3.frac (458278047608097332841403285157816919402872499202134170812570880926307756917511797314413180584103487162752106556825256895829701733350584623311015572727443713142199896317) (457156952833007945418035260945841248443442975850614383615387927686190279969851766410697556819003277992682980568235086199336937477650520293032067072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (457156952833007945418035260945841248443442975850614383615387927686190279969851766410697556819003277992682980568235086199336937477650520293032067072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1102207979388 : Int) * 457156952833007945418035260945841248443442975850614383615387927686190279969851766410697556819003277992682980568235086199336937477650520293032067072000000000000000000000 ≤ (458278046831438928860893071693939336847779812328778776653403533863457067190132755176664146793031851335067031295378582252752306543063204574220213910983919537260413105923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 396466054812368787232917782629775575139985705299843370035967431657543116412163041002737159170833708681976421753623180668690120841992099830839024237805497699601636917248 rfl
  have hInt115 : (458278046831438928860893071693939336847779812328778776653403533863457067190132755176664146793031851335067031295378582252752306543063204574220213910983919537260413105923 : Int) * 1099511627776 < ((1102207979388 : Int)+1) * 457156952833007945418035260945841248443442975850614383615387927686190279969851766410697556819003277992682980568235086199336937477650520293032067072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60690898020639158185117478316065673303457270550771013579420496028647163557688725407960397648169569310706558814611905530646816635658420462193042834194502300398363082751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P04LogY) * q11EdgeS002G019082P04LogP6) / ((1 : Rat) - (q11EdgeS002G019082P04LogY ^ 2))))) + ((q11EdgeS002G019082P04LogK : Rat) * L2.lo))) = N3.frac (1102207979388) 1099511627776 := root129_rdn_cert (1102207979388 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (457156952833007945418035260945841248443442975850614383615387927686190279969851766410697556819003277992682980568235086199336937477650520293032067072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1102207981257 : Int)-1) * 457156952833007945418035260945841248443442975850614383615387927686190279969851766410697556819003277992682980568235086199336937477650520293032067072000000000000000000000 < (458278047608097332841403285157816919402872499202134170812570880926307756917511797314413180584103487162752106556825256895829701733350584623311015572727443713142199896317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372224149274509331004322507744104825464964211248347378353812954848952427753198346012103625593808564964470733722772755930201415596994316379325746592397811757083097300991 rfl
  have hInt119 : (458278047608097332841403285157816919402872499202134170812570880926307756917511797314413180584103487162752106556825256895829701733350584623311015572727443713142199896317 : Int) * 1099511627776 ≤ (1102207981257 : Int) * 457156952833007945418035260945841248443442975850614383615387927686190279969851766410697556819003277992682980568235086199336937477650520293032067072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84932803558498614413712753201736422978478764602267005261574972837237852216653420398593931225194713028212246845462330269135521880656203913706320479602188242916902699008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P04LogY) * q11EdgeS002G019082P04LogP6) / ((1 : Rat) - (q11EdgeS002G019082P04LogY ^ 2))))) + ((q11EdgeS002G019082P04LogUp - q11EdgeS002G019082P04LogDown) / q11EdgeS002G019082P04LogDown)) + ((q11EdgeS002G019082P04LogK : Rat) * L2.hi))) = N3.frac (1102207981257) 1099511627776 := root129_rup_cert (1102207981257 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G019082P04LogPositive.lo = N3.frac (275551994847) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G019082P04LogPositive.hi = N3.frac (1102207981257) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1102207979388 : Int) * 274877906944 = (275551994847 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P04LogY) * q11EdgeS002G019082P04LogP6) / ((1 : Rat) - (q11EdgeS002G019082P04LogY ^ 2))))) + ((q11EdgeS002G019082P04LogK : Rat) * L2.lo))) = q11EdgeS002G019082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1102207981257 : Int) * 1099511627776 = (1102207981257 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G019082P04LogY * q11EdgeS002G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P04LogY) * q11EdgeS002G019082P04LogP6) / ((1 : Rat) - (q11EdgeS002G019082P04LogY ^ 2))))) + ((q11EdgeS002G019082P04LogUp - q11EdgeS002G019082P04LogDown) / q11EdgeS002G019082P04LogDown)) + ((q11EdgeS002G019082P04LogK : Rat) * L2.hi))) = q11EdgeS002G019082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G019082P04LogValue : QI := ⟨((275551994847 : Rat) / 274877906944), ((1102207981257 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P04LogValue_exact : logI q11EdgeS002G019082P04LogArgument = q11EdgeS002G019082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082P04LogArgument q11EdgeS002G019082P04LogK q11EdgeS002G019082P04LogPositive q11EdgeS002G019082P04LogValue q11EdgeS002G019082P04LogK_exact q11EdgeS002G019082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P04LogArgument = N3.frac (4307677387944586170344754233936514134074841) (1580824508048140089032503051281396025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt7 : (0 : Int) * 1580824508048140089032503051281396025000000 < (4307677387944586170344754233936514134074841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4307677387944586170344754233936514134074840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P04LogPositive.lo = N3.frac (275551994847) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G019082P04LogPositive.hi = N3.frac (1102207981257) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082P04LogValue.lo = N3.frac (275551994847) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G019082P04LogValue.hi = N3.frac (1102207981257) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (275551994847 : Int) * 274877906944 = (275551994847 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G019082P04LogPositive.lo = q11EdgeS002G019082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1102207981257 : Int) * 1099511627776 = (1102207981257 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082P04LogPositive.hi = q11EdgeS002G019082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082P04AtanMagnitude : Rat := ((2063920944190390946971 : Rat) / 218878331675000000000)
def q11EdgeS002G019082P04AtanReduced : Rat := ((218878331675000000000 : Rat) / 2063920944190390946971)
def q11EdgeS002G019082P04AtanRatio : Rat := ((218878331675000000000 : Rat) / 2063920944190390946971)
def q11EdgeS002G019082P04AtanDown : Rat := ((116602950041 : Rat) / 1099511627776)
def q11EdgeS002G019082P04AtanUp : Rat := ((58301475021 : Rat) / 549755813888)
def q11EdgeS002G019082P04AtanIndex : Nat := 0
theorem q11EdgeS002G019082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082P04AtanArgument = q11EdgeS002G019082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082P04AtanArgument = N3.frac (2063920944190390946971) (218878331675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (0 : Int) * 218878331675000000000 ≤ (2063920944190390946971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2063920944190390946971 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082P04AtanMagnitude = N3.frac (2063920944190390946971) (218878331675000000000) := rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2063920944190390946971 : Int) * 218878331675000000000 = (2063920944190390946971 : Int) * 218878331675000000000 := rfl
  have hBridge11 : q11EdgeS002G019082P04AtanArgument = q11EdgeS002G019082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082P04AtanMagnitude = q11EdgeS002G019082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G019082P04AtanMagnitude = N3.frac (2063920944190390946971) (218878331675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (1 : Int) * 218878331675000000000 < (2063920944190390946971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1845042612515390946970 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2063920944190390946971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2063920944190390946971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218878331675000000000 * (2063920944190390946971 : Int) = (218878331675000000000 : Int) * 1 * (2063920944190390946971 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082P04AtanMagnitude) = N3.frac (218878331675000000000) (2063920944190390946971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082P04AtanReduced = N3.frac (218878331675000000000) (2063920944190390946971) := rfl
  have hInt14 : (2063920944190390946971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2063920944190390946971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218878331675000000000 : Int) * 2063920944190390946971 = (218878331675000000000 : Int) * 2063920944190390946971 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082P04AtanMagnitude) = q11EdgeS002G019082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082P04AtanIndex_exact : atIdx q11EdgeS002G019082P04AtanReduced = q11EdgeS002G019082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G019082P04AtanReduced = N3.frac (218878331675000000000) (2063920944190390946971) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2063920944190390946971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2063920944190390946970 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (218878331675000000000 : Int) * 8 < (1 : Int) * 2063920944190390946971 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312894290790390946970 rfl
  have hBridge13 : q11EdgeS002G019082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G019082P04AtanIndex]
theorem q11EdgeS002G019082P04AtanRatio_exact : (q11EdgeS002G019082P04AtanReduced - (q11EdgeS002G019082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082P04AtanReduced * ((q11EdgeS002G019082P04AtanIndex : Rat) / 4)) = q11EdgeS002G019082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G019082P04AtanReduced = N3.frac (218878331675000000000) (2063920944190390946971) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G019082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G019082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G019082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2063920944190390946971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2063920944190390946971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218878331675000000000 : Int) * 1 - (0 : Int) * 2063920944190390946971) * (2063920944190390946971 : Int) = (218878331675000000000 : Int) * 2063920944190390946971 * 1 := rfl
  have hBridge16 : (q11EdgeS002G019082P04AtanReduced - ((q11EdgeS002G019082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (218878331675000000000) (2063920944190390946971) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2063920944190390946971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218878331675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2063920944190390946971 * 1 := rfl
  have hBridge22 : (q11EdgeS002G019082P04AtanReduced * ((q11EdgeS002G019082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082P04AtanReduced * ((q11EdgeS002G019082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2063920944190390946971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2063920944190390946971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (218878331675000000000 : Int) * 1 * (2063920944190390946971 : Int) = (218878331675000000000 : Int) * 2063920944190390946971 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P04AtanReduced - ((q11EdgeS002G019082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P04AtanReduced * ((q11EdgeS002G019082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (218878331675000000000) (2063920944190390946971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082P04AtanRatio = N3.frac (218878331675000000000) (2063920944190390946971) := rfl
  have hInt35 : (2063920944190390946971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2063920944190390946971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (218878331675000000000 : Int) * 2063920944190390946971 = (218878331675000000000 : Int) * 2063920944190390946971 := rfl
  have hBridge38 : ((q11EdgeS002G019082P04AtanReduced - ((q11EdgeS002G019082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P04AtanReduced * ((q11EdgeS002G019082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082P04AtanDown_exact : rdn q11EdgeS002G019082P04AtanRatio = q11EdgeS002G019082P04AtanDown := by
  have hBridge1 : q11EdgeS002G019082P04AtanRatio = N3.frac (218878331675000000000) (2063920944190390946971) := rfl
  have hInt2 : 0 < (2063920944190390946971 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (116602950041 : Int) * 2063920944190390946971 ≤ (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 868765822881806724189 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 < ((116602950041 : Int)+1) * 2063920944190390946971 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195155121308584222781 rfl
  have hBridge5 : (rdn q11EdgeS002G019082P04AtanRatio) = N3.frac (116602950041) 1099511627776 := root129_rdn_cert (116602950041 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116602950041 : Int) * 1099511627776 = (116602950041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082P04AtanRatio) = q11EdgeS002G019082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082P04AtanUp_exact : rup q11EdgeS002G019082P04AtanRatio = q11EdgeS002G019082P04AtanUp := by
  have hBridge1 : q11EdgeS002G019082P04AtanRatio = N3.frac (218878331675000000000) (2063920944190390946971) := rfl
  have hInt2 : 0 < (2063920944190390946971 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((116602950042 : Int)-1) * 2063920944190390946971 < (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868765822881806724188 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 ≤ (116602950042 : Int) * 2063920944190390946971 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1195155121308584222782 rfl
  have hBridge5 : (rup q11EdgeS002G019082P04AtanRatio) = N3.frac (116602950042) 1099511627776 := root129_rup_cert (116602950042 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P04AtanUp = N3.frac (58301475021) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116602950042 : Int) * 549755813888 = (58301475021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082P04AtanRatio) = q11EdgeS002G019082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082P04AtanH0 : Rat := ((8914177541925348633154663929919806977213467953318591770072655608931354703937093957240010632270259063370888776060602074801333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G019082P04AtanH1 : Rat := ((2450550015567966090768362253880457094500093675586658437640423457379129436544953446783012532524967547 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G019082P04AtanH2 : Rat := ((1214674149175622955568905206637075311903416215605598604269159184957340529493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G019082P04AtanH3 : Rat := ((143434670296237219213784522559048371426650699074655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G019082P04AtanH4 : Rat := ((13175817784136545444652807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G019082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P04AtanP1 : Rat := ((13596247958263941901681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G019082P04AtanP2 : Rat := ((184857958542596408847591531362258982670625761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G019082P04AtanP3 : Rat := ((2513374641403616840930799846896721333887118477976555425416607804241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G019082P04AtanP4 : Rat := ((34172464836536292609808670305743013062472075083962898673560861513616917415409515316829121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G019082P04AtanP5 : Rat := ((464617305262602917543084116295760043977463043855740942790782157164783568827312993619363974357291293419659652401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G019082P04AtanP6 : Rat := ((6317052088050759546514912896356762479891420375488750026897349692644014537059783138563207408243382057025791969745335177404507377586081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G019082P04AtanH6_exact : hsum (-q11EdgeS002G019082P04AtanDown ^ 2) 6 0 = q11EdgeS002G019082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge8 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (-13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082P04AtanH5_exact : hsum (-q11EdgeS002G019082P04AtanDown ^ 2) 5 1 = q11EdgeS002G019082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge8 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (-13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13596247958263941901681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH6)) = q11EdgeS002G019082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P04AtanDown ^ 2) 5 0 q11EdgeS002G019082P04AtanH6 q11EdgeS002G019082P04AtanH5 q11EdgeS002G019082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_99822aaabf62b302 : q11EdgeS002G019082P04AtanH4 = N3.frac (13175817784136545444652807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanH4_exact : hsum (-q11EdgeS002G019082P04AtanDown ^ 2) 4 2 = q11EdgeS002G019082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge8 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (-13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P04AtanH4 = N3.frac (13175817784136545444652807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_99822aaabf62b302
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13596247958263941901681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13596247958263941901681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH5) = N3.frac (-13596247958263941901681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13596247958263941901681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13175817784136545444652807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH5)) = N3.frac (13175817784136545444652807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13175817784136545444652807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13175817784136545444652807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH5)) = q11EdgeS002G019082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P04AtanDown ^ 2) 4 1 q11EdgeS002G019082P04AtanH5 q11EdgeS002G019082P04AtanH4 q11EdgeS002G019082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_06f6fb7e695e4611 : q11EdgeS002G019082P04AtanH3 = N3.frac (143434670296237219213784522559048371426650699074655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanH3_exact : hsum (-q11EdgeS002G019082P04AtanDown ^ 2) 3 3 = q11EdgeS002G019082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge8 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (-13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P04AtanH3 = N3.frac (143434670296237219213784522559048371426650699074655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06f6fb7e695e4611
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P04AtanH4 = N3.frac (13175817784136545444652807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_99822aaabf62b302
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13596247958263941901681 : Int) * (13175817784136545444652807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-179141685646024241197182268551949645612374668567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH4) = N3.frac (-179141685646024241197182268551949645612374668567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-179141685646024241197182268551949645612374668567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143434670296237219213784522559048371426650699074655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH4)) = N3.frac (143434670296237219213784522559048371426650699074655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143434670296237219213784522559048371426650699074655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143434670296237219213784522559048371426650699074655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH4)) = q11EdgeS002G019082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P04AtanDown ^ 2) 3 2 q11EdgeS002G019082P04AtanH4 q11EdgeS002G019082P04AtanH3 q11EdgeS002G019082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cf2d8fd5d3277ebf : q11EdgeS002G019082P04AtanH2 = N3.frac (1214674149175622955568905206637075311903416215605598604269159184957340529493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanH2_exact : hsum (-q11EdgeS002G019082P04AtanDown ^ 2) 2 4 = q11EdgeS002G019082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge8 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (-13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P04AtanH2 = N3.frac (1214674149175622955568905206637075311903416215605598604269159184957340529493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf2d8fd5d3277ebf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P04AtanH3 = N3.frac (143434670296237219213784522559048371426650699074655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_06f6fb7e695e4611
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13596247958263941901681 : Int) * (143434670296237219213784522559048371426650699074655 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1950173343159476966463992275553443913006024985841066741822782507688995055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH3) = N3.frac (-1950173343159476966463992275553443913006024985841066741822782507688995055) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1950173343159476966463992275553443913006024985841066741822782507688995055 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214674149175622955568905206637075311903416215605598604269159184957340529493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH3)) = N3.frac (1214674149175622955568905206637075311903416215605598604269159184957340529493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214674149175622955568905206637075311903416215605598604269159184957340529493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214674149175622955568905206637075311903416215605598604269159184957340529493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH3)) = q11EdgeS002G019082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P04AtanDown ^ 2) 2 3 q11EdgeS002G019082P04AtanH3 q11EdgeS002G019082P04AtanH2 q11EdgeS002G019082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_edfbd2541eb19097 : q11EdgeS002G019082P04AtanH1 = N3.frac (2450550015567966090768362253880457094500093675586658437640423457379129436544953446783012532524967547) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanH1_exact : hsum (-q11EdgeS002G019082P04AtanDown ^ 2) 1 5 = q11EdgeS002G019082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge8 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (-13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P04AtanH1 = N3.frac (2450550015567966090768362253880457094500093675586658437640423457379129436544953446783012532524967547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edfbd2541eb19097
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P04AtanH2 = N3.frac (1214674149175622955568905206637075311903416215605598604269159184957340529493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf2d8fd5d3277ebf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13596247958263941901681 : Int) * (1214674149175622955568905206637075311903416215605598604269159184957340529493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-16515010920685054397887816745375597866030047735275511648409599655534346731686388493508677886777733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH2) = N3.frac (-16515010920685054397887816745375597866030047735275511648409599655534346731686388493508677886777733) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-16515010920685054397887816745375597866030047735275511648409599655534346731686388493508677886777733 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2450550015567966090768362253880457094500093675586658437640423457379129436544953446783012532524967547 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH2)) = N3.frac (2450550015567966090768362253880457094500093675586658437640423457379129436544953446783012532524967547) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2450550015567966090768362253880457094500093675586658437640423457379129436544953446783012532524967547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2450550015567966090768362253880457094500093675586658437640423457379129436544953446783012532524967547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH2)) = q11EdgeS002G019082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P04AtanDown ^ 2) 1 4 q11EdgeS002G019082P04AtanH2 q11EdgeS002G019082P04AtanH1 q11EdgeS002G019082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b3f33d7f0d4dc97f : q11EdgeS002G019082P04AtanH0 = N3.frac (8914177541925348633154663929919806977213467953318591770072655608931354703937093957240010632270259063370888776060602074801333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanH0_exact : hsum (-q11EdgeS002G019082P04AtanDown ^ 2) 0 6 = q11EdgeS002G019082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge8 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (-13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P04AtanH0 = N3.frac (8914177541925348633154663929919806977213467953318591770072655608931354703937093957240010632270259063370888776060602074801333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3f33d7f0d4dc97f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P04AtanH1 = N3.frac (2450550015567966090768362253880457094500093675586658437640423457379129436544953446783012532524967547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edfbd2541eb19097
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13596247958263941901681 : Int) * (2450550015567966090768362253880457094500093675586658437640423457379129436544953446783012532524967547 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-33318285645789630003096001070629167338962618834667701885579061481989306351260782151710516845418522554515714824967989746507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH1) = N3.frac (-33318285645789630003096001070629167338962618834667701885579061481989306351260782151710516845418522554515714824967989746507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-33318285645789630003096001070629167338962618834667701885579061481989306351260782151710516845418522554515714824967989746507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8914177541925348633154663929919806977213467953318591770072655608931354703937093957240010632270259063370888776060602074801333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH1)) = N3.frac (8914177541925348633154663929919806977213467953318591770072655608931354703937093957240010632270259063370888776060602074801333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8914177541925348633154663929919806977213467953318591770072655608931354703937093957240010632270259063370888776060602074801333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8914177541925348633154663929919806977213467953318591770072655608931354703937093957240010632270259063370888776060602074801333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P04AtanDown ^ 2)) * q11EdgeS002G019082P04AtanH1)) = q11EdgeS002G019082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P04AtanDown ^ 2) 0 5 q11EdgeS002G019082P04AtanH1 q11EdgeS002G019082P04AtanH0 q11EdgeS002G019082P04AtanH1_exact hBridge33
theorem q11EdgeS002G019082P04AtanP0_exact : (q11EdgeS002G019082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G019082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1df3ba6e2139bcc0 : q11EdgeS002G019082P04AtanP1 = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanP1_exact : (q11EdgeS002G019082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G019082P04AtanP1 = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1df3ba6e2139bcc0
  have hBridge2 : q11EdgeS002G019082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge10 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13596247958263941901681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P04AtanP0 * (q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13596247958263941901681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13596247958263941901681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P04AtanP0 * (q11EdgeS002G019082P04AtanDown ^ 2)) = q11EdgeS002G019082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P04AtanDown ^ 2) 0 q11EdgeS002G019082P04AtanP0 q11EdgeS002G019082P04AtanP1 q11EdgeS002G019082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_019f1d908d4d2871 : q11EdgeS002G019082P04AtanP2 = N3.frac (184857958542596408847591531362258982670625761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanP2_exact : (q11EdgeS002G019082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G019082P04AtanP2 = N3.frac (184857958542596408847591531362258982670625761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_019f1d908d4d2871
  have hBridge2 : q11EdgeS002G019082P04AtanP1 = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1df3ba6e2139bcc0
  have hBridge3 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge10 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13596247958263941901681 : Int) * (13596247958263941901681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (184857958542596408847591531362258982670625761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P04AtanP1 * (q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (184857958542596408847591531362258982670625761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184857958542596408847591531362258982670625761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (184857958542596408847591531362258982670625761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P04AtanP1 * (q11EdgeS002G019082P04AtanDown ^ 2)) = q11EdgeS002G019082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P04AtanDown ^ 2) 1 q11EdgeS002G019082P04AtanP1 q11EdgeS002G019082P04AtanP2 q11EdgeS002G019082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_531e5416d83ee674 : q11EdgeS002G019082P04AtanP3 = N3.frac (2513374641403616840930799846896721333887118477976555425416607804241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanP3_exact : (q11EdgeS002G019082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G019082P04AtanP3 = N3.frac (2513374641403616840930799846896721333887118477976555425416607804241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_531e5416d83ee674
  have hBridge2 : q11EdgeS002G019082P04AtanP2 = N3.frac (184857958542596408847591531362258982670625761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_019f1d908d4d2871
  have hBridge3 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge10 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184857958542596408847591531362258982670625761 : Int) * (13596247958263941901681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2513374641403616840930799846896721333887118477976555425416607804241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P04AtanP2 * (q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (2513374641403616840930799846896721333887118477976555425416607804241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2513374641403616840930799846896721333887118477976555425416607804241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2513374641403616840930799846896721333887118477976555425416607804241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P04AtanP2 * (q11EdgeS002G019082P04AtanDown ^ 2)) = q11EdgeS002G019082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P04AtanDown ^ 2) 2 q11EdgeS002G019082P04AtanP2 q11EdgeS002G019082P04AtanP3 q11EdgeS002G019082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e3bd419c4e98b9e4 : q11EdgeS002G019082P04AtanP4 = N3.frac (34172464836536292609808670305743013062472075083962898673560861513616917415409515316829121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanP4_exact : (q11EdgeS002G019082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G019082P04AtanP4 = N3.frac (34172464836536292609808670305743013062472075083962898673560861513616917415409515316829121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3bd419c4e98b9e4
  have hBridge2 : q11EdgeS002G019082P04AtanP3 = N3.frac (2513374641403616840930799846896721333887118477976555425416607804241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_531e5416d83ee674
  have hBridge3 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge10 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2513374641403616840930799846896721333887118477976555425416607804241 : Int) * (13596247958263941901681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (34172464836536292609808670305743013062472075083962898673560861513616917415409515316829121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P04AtanP3 * (q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (34172464836536292609808670305743013062472075083962898673560861513616917415409515316829121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34172464836536292609808670305743013062472075083962898673560861513616917415409515316829121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (34172464836536292609808670305743013062472075083962898673560861513616917415409515316829121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P04AtanP3 * (q11EdgeS002G019082P04AtanDown ^ 2)) = q11EdgeS002G019082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P04AtanDown ^ 2) 3 q11EdgeS002G019082P04AtanP3 q11EdgeS002G019082P04AtanP4 q11EdgeS002G019082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b357242606db2758 : q11EdgeS002G019082P04AtanP5 = N3.frac (464617305262602917543084116295760043977463043855740942790782157164783568827312993619363974357291293419659652401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanP5_exact : (q11EdgeS002G019082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G019082P04AtanP5 = N3.frac (464617305262602917543084116295760043977463043855740942790782157164783568827312993619363974357291293419659652401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b357242606db2758
  have hBridge2 : q11EdgeS002G019082P04AtanP4 = N3.frac (34172464836536292609808670305743013062472075083962898673560861513616917415409515316829121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3bd419c4e98b9e4
  have hBridge3 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge10 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34172464836536292609808670305743013062472075083962898673560861513616917415409515316829121 : Int) * (13596247958263941901681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (464617305262602917543084116295760043977463043855740942790782157164783568827312993619363974357291293419659652401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P04AtanP4 * (q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (464617305262602917543084116295760043977463043855740942790782157164783568827312993619363974357291293419659652401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (464617305262602917543084116295760043977463043855740942790782157164783568827312993619363974357291293419659652401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (464617305262602917543084116295760043977463043855740942790782157164783568827312993619363974357291293419659652401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P04AtanP4 * (q11EdgeS002G019082P04AtanDown ^ 2)) = q11EdgeS002G019082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P04AtanDown ^ 2) 4 q11EdgeS002G019082P04AtanP4 q11EdgeS002G019082P04AtanP5 q11EdgeS002G019082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1a09f99e24ab0ad4 : q11EdgeS002G019082P04AtanP6 = N3.frac (6317052088050759546514912896356762479891420375488750026897349692644014537059783138563207408243382057025791969745335177404507377586081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanP6_exact : (q11EdgeS002G019082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G019082P04AtanP6 = N3.frac (6317052088050759546514912896356762479891420375488750026897349692644014537059783138563207408243382057025791969745335177404507377586081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a09f99e24ab0ad4
  have hBridge2 : q11EdgeS002G019082P04AtanP5 = N3.frac (464617305262602917543084116295760043977463043855740942790782157164783568827312993619363974357291293419659652401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b357242606db2758
  have hBridge3 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116602950041 : Int) * (116602950041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13596247958263941901681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P04AtanDown ^ 2) = (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanDown) := pow_two q11EdgeS002G019082P04AtanDown
  have hBridge10 : (q11EdgeS002G019082P04AtanDown ^ 2) = N3.frac (13596247958263941901681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (464617305262602917543084116295760043977463043855740942790782157164783568827312993619363974357291293419659652401 : Int) * (13596247958263941901681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6317052088050759546514912896356762479891420375488750026897349692644014537059783138563207408243382057025791969745335177404507377586081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P04AtanP5 * (q11EdgeS002G019082P04AtanDown ^ 2)) = N3.frac (6317052088050759546514912896356762479891420375488750026897349692644014537059783138563207408243382057025791969745335177404507377586081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6317052088050759546514912896356762479891420375488750026897349692644014537059783138563207408243382057025791969745335177404507377586081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6317052088050759546514912896356762479891420375488750026897349692644014537059783138563207408243382057025791969745335177404507377586081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P04AtanP5 * (q11EdgeS002G019082P04AtanDown ^ 2)) = q11EdgeS002G019082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P04AtanDown ^ 2) 5 q11EdgeS002G019082P04AtanP5 q11EdgeS002G019082P04AtanP6 q11EdgeS002G019082P04AtanP5_exact hBridge19
def q11EdgeS002G019082P04AtanSeries : QI := ⟨((16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799 : Rat) / (45045 * 2 ^ 520)), ((16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G019082P04AtanShifted : QI := ⟨((16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799 : Rat) / (45045 * 2 ^ 520)), ((16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G019082P04AtanPositive : QI := ⟨((4320698661688667006258821478126997051159218222468398053387572373255722574405927782397245787014156586490773208993897018627033418522102071111632468886476085584578312529192874307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4320698661691446465477831249136098342861850208790618686038655958659119592451998155093688337089277463889645193930991949982071765672944768577062754507481303865824373716191874749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G019082P04AtanValue : QI := ⟨((805470038499 : Rat) / 549755813888), ((201367509625 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_de2ce04a352e3481 : q11EdgeS002G019082P04AtanSeries.lo = N3.frac (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_898d702e52f07a3c : q11EdgeS002G019082P04AtanSeries.hi = N3.frac (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanSeries_exact : atser q11EdgeS002G019082P04AtanRatio = q11EdgeS002G019082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082P04AtanRatio q11EdgeS002G019082P04AtanDown q11EdgeS002G019082P04AtanUp q11EdgeS002G019082P04AtanH0 q11EdgeS002G019082P04AtanP6 q11EdgeS002G019082P04AtanSeries
    q11EdgeS002G019082P04AtanDown_exact q11EdgeS002G019082P04AtanUp_exact q11EdgeS002G019082P04AtanH0_exact q11EdgeS002G019082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P04AtanDown = N3.frac (116602950041) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082P04AtanUp = N3.frac (58301475021) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082P04AtanH0 = N3.frac (8914177541925348633154663929919806977213467953318591770072655608931354703937093957240010632270259063370888776060602074801333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3f33d7f0d4dc97f
  have hBridge7 : q11EdgeS002G019082P04AtanP6 = N3.frac (6317052088050759546514912896356762479891420375488750026897349692644014537059783138563207408243382057025791969745335177404507377586081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a09f99e24ab0ad4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (116602950041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116602950041 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G019082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (116602950041 : Int) * (8914177541925348633154663929919806977213467953318591770072655608931354703937093957240010632270259063370888776060602074801333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1039419398577725609623240914446583978100385229153162276322255620908421185941627312702779950000917839976363197008762020516440776799204653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanH0) = N3.frac (1039419398577725609623240914446583978100385229153162276322255620908421185941627312702779950000917839976363197008762020516440776799204653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (116602950041 : Int) * (6317052088050759546514912896356762479891420375488750026897349692644014537059783138563207408243382057025791969745335177404507377586081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (736586909029377448474382204115354186355282557147644180343849072446676732262459636336179853944124169564254234096674301183697645796885726019979321 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanP6) = N3.frac (736586909029377448474382204115354186355282557147644180343849072446676732262459636336179853944124169564254234096674301183697645796885726019979321) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (736586909029377448474382204115354186355282557147644180343849072446676732262459636336179853944124169564254234096674301183697645796885726019979321 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (736586909029377448474382204115354186355282557147644180343849072446676732262459636336179853944124169564254234096674301183697645796885726019979321 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanP6) / (13 : Rat)) = N3.frac (736586909029377448474382204115354186355282557147644180343849072446676732262459636336179853944124169564254234096674301183697645796885726019979321) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1039419398577725609623240914446583978100385229153162276322255620908421185941627312702779950000917839976363197008762020516440776799204653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (736586909029377448474382204115354186355282557147644180343849072446676732262459636336179853944124169564254234096674301183697645796885726019979321 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanH0) - ((q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanP6) / (13 : Rat))) = N3.frac (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1039419398577725609623240914446583978100385229153162276322255620908421185941627312702779950000917839976363197008762020516440776799204653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (736586909029377448474382204115354186355282557147644180343849072446676732262459636336179853944124169564254234096674301183697645796885726019979321 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16335552328538536387241872136838593480699915904621244758854694341290583616403945813133359641587438764504990979435125648937631643959129896773962522495582199827329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanH0) + ((q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanP6) / (13 : Rat))) = N3.frac (16335552328538536387241872136838593480699915904621244758854694341290583616403945813133359641587438764504990979435125648937631643959129896773962522495582199827329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58301475021 : Int) * 1099511627776 - (116602950041 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G019082P04AtanUp - q11EdgeS002G019082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16335552328538536387241872136838593480699915904621244758854694341290583616403945813133359641587438764504990979435125648937631643959129896773962522495582199827329 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanH0) + ((q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P04AtanUp - q11EdgeS002G019082P04AtanDown)) = N3.frac (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G019082P04AtanSeries.lo = N3.frac (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de2ce04a352e3481
  have hBridge52 : q11EdgeS002G019082P04AtanSeries.hi = N3.frac (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_898d702e52f07a3c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanH0) - ((q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanP6) / (13 : Rat))) = q11EdgeS002G019082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanH0) + ((q11EdgeS002G019082P04AtanDown * q11EdgeS002G019082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P04AtanUp - q11EdgeS002G019082P04AtanDown)) = q11EdgeS002G019082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_826ff245b023b8d7 : q11EdgeS002G019082P04AtanShifted.lo = N3.frac (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b3b7c1df1e0de3d : q11EdgeS002G019082P04AtanShifted.hi = N3.frac (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanShifted_exact : atanS q11EdgeS002G019082P04AtanReduced = q11EdgeS002G019082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082P04AtanReduced q11EdgeS002G019082P04AtanRatio q11EdgeS002G019082P04AtanIndex q11EdgeS002G019082P04AtanSeries q11EdgeS002G019082P04AtanShifted
    q11EdgeS002G019082P04AtanIndex_exact q11EdgeS002G019082P04AtanRatio_exact q11EdgeS002G019082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P04AtanSeries.lo = N3.frac (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de2ce04a352e3481
  have hBridge5 : q11EdgeS002G019082P04AtanSeries.hi = N3.frac (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_898d702e52f07a3c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G019082P04AtanSeries.lo) = N3.frac (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G019082P04AtanSeries.hi) = N3.frac (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G019082P04AtanShifted.lo = N3.frac (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_826ff245b023b8d7
  have hBridge17 : q11EdgeS002G019082P04AtanShifted.hi = N3.frac (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b3b7c1df1e0de3d
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G019082P04AtanSeries.lo) = q11EdgeS002G019082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G019082P04AtanSeries.hi) = q11EdgeS002G019082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G019082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c2eecc244c859bf3 : q11EdgeS002G019082P04AtanPositive.lo = N3.frac (4320698661688667006258821478126997051159218222468398053387572373255722574405927782397245787014156586490773208993897018627033418522102071111632468886476085584578312529192874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8559c7ba0e043e65 : q11EdgeS002G019082P04AtanPositive.hi = N3.frac (4320698661691446465477831249136098342861850208790618686038655958659119592451998155093688337089277463889645193930991949982071765672944768577062754507481303865824373716191874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P04AtanPositive_exact : atanP q11EdgeS002G019082P04AtanMagnitude = q11EdgeS002G019082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082P04AtanMagnitude q11EdgeS002G019082P04AtanReduced q11EdgeS002G019082P04AtanShifted q11EdgeS002G019082P04AtanPositive
    q11EdgeS002G019082P04AtanReduced_exact q11EdgeS002G019082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P04AtanMagnitude = N3.frac (2063920944190390946971) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (1 : Int) * 218878331675000000000 < (2063920944190390946971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1845042612515390946970 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082P04AtanShifted.lo = N3.frac (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_826ff245b023b8d7
  have hBridge24 : q11EdgeS002G019082P04AtanShifted.hi = N3.frac (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b3b7c1df1e0de3d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16335552328679155550690856006901177527915949080863690362191037966781034341650270683108495983945757952917485975276020053049995405287455350838436063307204040805249 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4320698661688667006258821478126997051159218222468398053387572373255722574405927782397245787014156586490773208993897018627033418522102071111632468886476085584578312529192874307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P04AtanShifted.hi) = N3.frac (4320698661688667006258821478126997051159218222468398053387572373255722574405927782397245787014156586490773208993897018627033418522102071111632468886476085584578312529192874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16335552328533431839962298551120666012025396500109802650733661167120800742331890343378780796307629038117158198940045367095341691051926872088590104414263743132799 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4320698661691446465477831249136098342861850208790618686038655958659119592451998155093688337089277463889645193930991949982071765672944768577062754507481303865824373716191874749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P04AtanShifted.lo) = N3.frac (4320698661691446465477831249136098342861850208790618686038655958659119592451998155093688337089277463889645193930991949982071765672944768577062754507481303865824373716191874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082P04AtanPositive.lo = N3.frac (4320698661688667006258821478126997051159218222468398053387572373255722574405927782397245787014156586490773208993897018627033418522102071111632468886476085584578312529192874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2eecc244c859bf3
  have hBridge46 : q11EdgeS002G019082P04AtanPositive.hi = N3.frac (4320698661691446465477831249136098342861850208790618686038655958659119592451998155093688337089277463889645193930991949982071765672944768577062754507481303865824373716191874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8559c7ba0e043e65
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4320698661688667006258821478126997051159218222468398053387572373255722574405927782397245787014156586490773208993897018627033418522102071111632468886476085584578312529192874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4320698661688667006258821478126997051159218222468398053387572373255722574405927782397245787014156586490773208993897018627033418522102071111632468886476085584578312529192874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P04AtanShifted.hi) = q11EdgeS002G019082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4320698661691446465477831249136098342861850208790618686038655958659119592451998155093688337089277463889645193930991949982071765672944768577062754507481303865824373716191874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4320698661691446465477831249136098342861850208790618686038655958659119592451998155093688337089277463889645193930991949982071765672944768577062754507481303865824373716191874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P04AtanShifted.lo) = q11EdgeS002G019082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082P04AtanValue_exact : atanI q11EdgeS002G019082P04AtanArgument = q11EdgeS002G019082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082P04AtanArgument q11EdgeS002G019082P04AtanMagnitude q11EdgeS002G019082P04AtanPositive q11EdgeS002G019082P04AtanValue
    q11EdgeS002G019082P04AtanMagnitude_exact q11EdgeS002G019082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P04AtanArgument = N3.frac (2063920944190390946971) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (0 : Int) * 218878331675000000000 ≤ (2063920944190390946971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2063920944190390946971 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P04AtanPositive.lo = N3.frac (4320698661688667006258821478126997051159218222468398053387572373255722574405927782397245787014156586490773208993897018627033418522102071111632468886476085584578312529192874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2eecc244c859bf3
  have hBridge10 : q11EdgeS002G019082P04AtanPositive.hi = N3.frac (4320698661691446465477831249136098342861850208790618686038655958659119592451998155093688337089277463889645193930991949982071765672944768577062754507481303865824373716191874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8559c7ba0e043e65
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1610940076998 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4320698661688667006258821478126997051159218222468398053387572373255722574405927782397245787014156586490773208993897018627033418522102071111632468886476085584578312529192874307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 888392473920456074340608658659780333145835376700295236238162625718466662680077399432990170018308198039499406689078376876310255155753077206070916810369808320112748749737951232 rfl
  have hInt13 : (4320698661688667006258821478126997051159218222468398053387572373255722574405927782397245787014156586490773208993897018627033418522102071111632468886476085584578312529192874307 : Int) * 1099511627776 < ((1610940076998 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2060605124733178136354273939212203743086137442579901832607334567799340274500893907061347856158098857137734407041440491095893571266435073395672753694899030079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G019082P04AtanPositive.lo) = N3.frac (1610940076998) 1099511627776 := root129_rdn_cert (1610940076998 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1610940077000 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4320698661691446465477831249136098342861850208790618686038655958659119592451998155093688337089277463889645193930991949982071765672944768577062754507481303865824373716191874749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 995442605497264868711701411612894081542838002625545404516034344019942169211640650503199132636966127291666531775753963627732529071527758004381816108150679225878453218101428223 rfl
  have hInt17 : (4320698661691446465477831249136098342861850208790618686038655958659119592451998155093688337089277463889645193930991949982071765672944768577062754507481303865824373716191874749 : Int) * 1099511627776 ≤ (1610940077000 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1953554993156369341983181186259089994689134816654651664329462849497864767969330655991138893539440927885567281954764904344471297350660392597361854397118159174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G019082P04AtanPositive.hi) = N3.frac (1610940077000) 1099511627776 := root129_rup_cert (1610940077000 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082P04AtanValue.lo = N3.frac (805470038499) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G019082P04AtanValue.hi = N3.frac (201367509625) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610940076998 : Int) * 549755813888 = (805470038499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082P04AtanPositive.lo) = q11EdgeS002G019082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610940077000 : Int) * 137438953472 = (201367509625 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082P04AtanPositive.hi) = q11EdgeS002G019082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082P04 : EV := ⟨⟨((-619792335923 : Rat) / 1099511627776), ((-154948083597 : Rat) / 274877906944)⟩, ⟨((275551994847 : Rat) / 549755813888), ((1102207981257 : Rat) / 2199023255552)⟩, ⟨((805470038499 : Rat) / 549755813888), ((201367509625 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G019082P04AtU_exact : edge q11EdgeS002G019082P04U q11EdgeS002G019082Y = q11EdgeS002G019082P04 := by
  refine q11Edge082_exact q11EdgeS002G019082P04U q11EdgeS002G019082Y q11EdgeS002G019082P04LogArgument q11EdgeS002G019082P04AtanArgument q11EdgeS002G019082P04LogValue q11EdgeS002G019082P04AtanValue q11EdgeS002G019082P04
    q11EdgeS002G019082P04LogArgument_exact q11EdgeS002G019082P04AtanArgument_exact q11EdgeS002G019082P04LogValue_exact q11EdgeS002G019082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P04U = N3.frac (2063920944190390946971) (1257308437913362645000) := rfl
  have hBridge5 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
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
  have hInt17 : 0 < (1257308437913362645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257308437913362644999 rfl
  have hInt18 : (0 : Int) * 1257308437913362645000 ≤ (2063920944190390946971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2063920944190390946971 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082P04LogValue.lo = N3.frac (275551994847) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G019082P04LogValue.hi = N3.frac (1102207981257) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (275551994847 : Int) * (549755813888 : Int) = (275551994847 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.lo) = N3.frac (275551994847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1102207981257 : Int) * (2199023255552 : Int) = (1102207981257 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.hi) = N3.frac (1102207981257) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082P04AtanValue.lo = N3.frac (805470038499) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G019082P04AtanValue.hi = N3.frac (201367509625) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((275551994847 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-274203819041 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.lo) - (1 : Rat)) = N3.frac (-274203819041) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (691212623593310597332871413760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2063920944190390946971 : Int) * (-274203819041 : Int) * (691212623593310597332871413760000 : Int) = (-565935005095711819474280711074811 : Int) * 1257308437913362645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.lo) - (1 : Rat))) = N3.frac (-565935005095711819474280711074811) (691212623593310597332871413760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (805470038499 : Int) * (2160039448729095616665223168 : Int) = (550937307002684816111953125 : Int) * 251461687582672529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082P04AtanValue.lo) = N3.frac (550937307002684816111953125) (2160039448729095616665223168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (691212623593310597332871413760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (691212623593310597332871413760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-565935005095711819474280711074811 : Int) * 2160039448729095616665223168 + (550937307002684816111953125 : Int) * 691212623593310597332871413760000) * (691212623593310597332871413760000 : Int) = (-389635066854852678318455711074811 : Int) * 691212623593310597332871413760000 * 2160039448729095616665223168 := rfl
  have hBridge57 : ((q11EdgeS002G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P04AtanValue.lo)) = N3.frac (-389635066854852678318455711074811) (691212623593310597332871413760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1102207981257 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1096815274295 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1096815274295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (552970098874648477866297131008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2063920944190390946971 : Int) * (-1096815274295 : Int) * (552970098874648477866297131008000 : Int) = (-452748003305075806641056432882089 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.hi) - (1 : Rat))) = N3.frac (-452748003305075806641056432882089) (552970098874648477866297131008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (14594861140061456869359616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (201367509625 : Int) * (14594861140061456869359616 : Int) = (3722549371644383857421875 : Int) * 251461687582672529 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082P04AtanValue.hi) = N3.frac (3722549371644383857421875) (14594861140061456869359616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (552970098874648477866297131008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (14594861140061456869359616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (552970098874648477866297131008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-452748003305075806641056432882089 : Int) * 14594861140061456869359616 + (3722549371644383857421875 : Int) * 552970098874648477866297131008000) * (552970098874648477866297131008000 : Int) = (-311708052712213391051056432882089 : Int) * 552970098874648477866297131008000 * 14594861140061456869359616 := rfl
  have hBridge77 : ((q11EdgeS002G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P04AtanValue.hi)) = N3.frac (-311708052712213391051056432882089) (552970098874648477866297131008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (691212623593310597332871413760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-619792335923 : Int) * 691212623593310597332871413760000 ≤ (-389635066854852678318455711074811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173664015212285740872851378929664 rfl
  have hInt80 : (-389635066854852678318455711074811 : Int) * 1099511627776 < ((-619792335923 : Int)+1) * 691212623593310597332871413760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517548608381024856460020034830335 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P04AtanValue.lo))) = N3.frac (-619792335923) 1099511627776 := root129_rdn_cert (-619792335923 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552970098874648477866297131008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-619792334388 : Int)-1) * 552970098874648477866297131008000 < (-311708052712213391051056432882089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341564718126006612319909168807935 rfl
  have hInt84 : (-311708052712213391051056432882089 : Int) * 1099511627776 ≤ (-619792334388 : Int) * 552970098874648477866297131008000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211405380748641865546387962200064 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P04AtanValue.hi))) = N3.frac (-619792334388) 1099511627776 := root129_rup_cert (-619792334388 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082P04.g.lo = N3.frac (-619792335923) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-619792335923 : Int) * 1099511627776 = (-619792335923 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P04AtanValue.lo))) = q11EdgeS002G019082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082P04.g.hi = N3.frac (-154948083597) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-619792334388 : Int) * 274877906944 = (-154948083597 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P04AtanValue.hi))) = q11EdgeS002G019082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082P04.l.lo = N3.frac (275551994847) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (275551994847 : Int) * 549755813888 = (275551994847 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.lo) = q11EdgeS002G019082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082P04.l.hi = N3.frac (1102207981257) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1102207981257 : Int) * 2199023255552 = (1102207981257 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P04LogValue.hi) = q11EdgeS002G019082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082P04.a.lo = N3.frac (805470038499) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (805470038499 : Int) * 549755813888 = (805470038499 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G019082P04AtanValue.lo = q11EdgeS002G019082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082P04.a.hi = N3.frac (201367509625) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (201367509625 : Int) * 137438953472 = (201367509625 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G019082P04AtanValue.hi = q11EdgeS002G019082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082P04_exact : edge (q11EdgeS002G019082X - pinnedEdge 4) q11EdgeS002G019082Y = q11EdgeS002G019082P04 := by
  rw [q11EdgeS002G019082P04U_exact]
  exact q11EdgeS002G019082P04AtU_exact

end Li2Lean.P0.Q11Data
end
