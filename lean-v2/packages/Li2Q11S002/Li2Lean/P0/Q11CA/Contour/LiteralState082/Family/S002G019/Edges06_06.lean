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
def q11EdgeS002G019082P06U : Rat := ((1749593834712050285721 : Rat) / 1257308437913362645000)
def q11EdgeS002G019082P06LogArgument : Rat := ((3108986310539248443603440298023357736489841 : Rat) / 1580824508048140089032503051281396025000000)
def q11EdgeS002G019082P06AtanArgument : Rat := ((1749593834712050285721 : Rat) / 218878331675000000000)
theorem q11EdgeS002G019082P06U_exact : q11EdgeS002G019082X - pinnedEdge 6 = q11EdgeS002G019082P06U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 32 - (32 : Int) * 1257308437913362645000) * (1257308437913362645000 : Int) = (1749593834712050285721 : Int) * 1257308437913362645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G019082X - pinnedEdge 6) = N3.frac (1749593834712050285721) (1257308437913362645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082P06U = N3.frac (1749593834712050285721) (1257308437913362645000) := rfl
  have hInt9 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1749593834712050285721 : Int) * 1257308437913362645000 = (1749593834712050285721 : Int) * 1257308437913362645000 := rfl
  have hBridge12 : (q11EdgeS002G019082X - pinnedEdge 6) = q11EdgeS002G019082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082P06LogArgument_exact : q11EdgeS002G019082P06U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082P06LogArgument := by
  have hBridge1 : q11EdgeS002G019082P06U = N3.frac (1749593834712050285721) (1257308437913362645000) := rfl
  have hInt2 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1749593834712050285721 : Int) * (1749593834712050285721 : Int) * (1580824508048140089032503051281396025000000 : Int) = (3061078586462417135297815298023357736489841 : Int) * 1257308437913362645000 * 1257308437913362645000 := rfl
  have hBridge6 : (q11EdgeS002G019082P06U * q11EdgeS002G019082P06U) = N3.frac (3061078586462417135297815298023357736489841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06U ^ 2) = (q11EdgeS002G019082P06U * q11EdgeS002G019082P06U) := pow_two q11EdgeS002G019082P06U
  have hBridge8 : (q11EdgeS002G019082P06U ^ 2) = N3.frac (3061078586462417135297815298023357736489841) (1580824508048140089032503051281396025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3061078586462417135297815298023357736489841 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 1580824508048140089032503051281396025000000) * (1580824508048140089032503051281396025000000 : Int) = (3108986310539248443603440298023357736489841 : Int) * 1580824508048140089032503051281396025000000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082P06U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (3108986310539248443603440298023357736489841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082P06LogArgument = N3.frac (3108986310539248443603440298023357736489841) (1580824508048140089032503051281396025000000) := rfl
  have hInt23 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3108986310539248443603440298023357736489841 : Int) * 1580824508048140089032503051281396025000000 = (3108986310539248443603440298023357736489841 : Int) * 1580824508048140089032503051281396025000000 := rfl
  have hBridge26 : ((q11EdgeS002G019082P06U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082P06AtanArgument_exact : q11EdgeS002G019082P06U / q11EdgeS002G019082Y = q11EdgeS002G019082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G019082P06U = N3.frac (1749593834712050285721) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1749593834712050285721 : Int) * 251461687582672529 * (218878331675000000000 : Int) = (1749593834712050285721 : Int) * 1257308437913362645000 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082P06U / q11EdgeS002G019082Y) = N3.frac (1749593834712050285721) (218878331675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082P06AtanArgument = N3.frac (1749593834712050285721) (218878331675000000000) := rfl
  have hInt10 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1749593834712050285721 : Int) * 218878331675000000000 = (1749593834712050285721 : Int) * 218878331675000000000 := rfl
  have hBridge13 : (q11EdgeS002G019082P06U / q11EdgeS002G019082Y) = q11EdgeS002G019082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082P06LogK : Int := 1
def q11EdgeS002G019082P06LogDown : Rat := ((1081197369357 : Rat) / 1099511627776)
def q11EdgeS002G019082P06LogUp : Rat := ((540598684679 : Rat) / 549755813888)
def q11EdgeS002G019082P06LogY : Rat := ((-18314258419 : Rat) / 2180708997133)
theorem q11EdgeS002G019082P06LogK_exact : logRed q11EdgeS002G019082P06LogArgument = q11EdgeS002G019082P06LogK := by
  have hBridge1 : q11EdgeS002G019082P06LogArgument = N3.frac (3108986310539248443603440298023357736489841) (1580824508048140089032503051281396025000000) := rfl
  have hInt2 : (1580824508048140089032503051281396025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (72196999023386041701099992814912087791761 : Int) * 3108986310539248443603440298023357736489841 + (-141988867507415526560509111701088190993004 : Int) * 1580824508048140089032503051281396025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082P06LogArgument.num = (3108986310539248443603440298023357736489841 : Int) ∧ q11EdgeS002G019082P06LogArgument.den = (1580824508048140089032503051281396025000000 : Nat) := N3.canonical hInt2 (72196999023386041701099992814912087791761) (-141988867507415526560509111701088190993004) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3108986310539248443603440298023357736489841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3108986310539248443603440298023357736489841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3108986310539248443603440298023357736489841 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3108986310539248443603440298023357736489841 : Int) * 1 * (3161649016096280178065006102562792050000000 : Int) = (3108986310539248443603440298023357736489841 : Int) * 1580824508048140089032503051281396025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082P06LogArgument / pow2z (1 : Int)) = N3.frac (3108986310539248443603440298023357736489841) (3161649016096280178065006102562792050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3161649016096280178065006102562792050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3161649016096280178065006102562792049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3108986310539248443603440298023357736489841 : Int) * 3 ≤ (4 : Int) * 3161649016096280178065006102562792050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3319637132767375381449703516181094990530477 rfl
  have hBridge42 : (q11EdgeS002G019082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3161649016096280178065006102562792050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3161649016096280178065006102562792049999999 rfl
  have hInt45 : (2 : Int) * 3161649016096280178065006102562792050000000 ≤ (3108986310539248443603440298023357736489841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3003660899425184974680308688944489109469523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G019082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G019082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3108986310539248443603440298023357736489841 : Int) - (Nat.log2 1580824508048140089032503051281396025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G019082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G019082P06LogDown_exact : rdn (q11EdgeS002G019082P06LogArgument / pow2z q11EdgeS002G019082P06LogK) = q11EdgeS002G019082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G019082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P06LogArgument = N3.frac (3108986310539248443603440298023357736489841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3161649016096280178065006102562792050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3108986310539248443603440298023357736489841 : Int) * 1 * (3161649016096280178065006102562792050000000 : Int) = (3108986310539248443603440298023357736489841 : Int) * 1580824508048140089032503051281396025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P06LogArgument / pow2z q11EdgeS002G019082P06LogK) = N3.frac (3108986310539248443603440298023357736489841) (3161649016096280178065006102562792050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3161649016096280178065006102562792050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1081197369357 : Int) * 3161649016096280178065006102562792050000000 ≤ (3108986310539248443603440298023357736489841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 864202604985044484254519748074738547423616 rfl
  have hInt18 : (3108986310539248443603440298023357736489841 : Int) * 1099511627776 < ((1081197369357 : Int)+1) * 3161649016096280178065006102562792050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297446411111235693810486354488053502576383 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082P06LogArgument / pow2z q11EdgeS002G019082P06LogK)) = N3.frac (1081197369357) 1099511627776 := root129_rdn_cert (1081197369357 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P06LogDown = N3.frac (1081197369357) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081197369357 : Int) * 1099511627776 = (1081197369357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082P06LogArgument / pow2z q11EdgeS002G019082P06LogK)) = q11EdgeS002G019082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P06LogUp_exact : rup (q11EdgeS002G019082P06LogArgument / pow2z q11EdgeS002G019082P06LogK) = q11EdgeS002G019082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G019082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P06LogArgument = N3.frac (3108986310539248443603440298023357736489841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3161649016096280178065006102562792050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3108986310539248443603440298023357736489841 : Int) * 1 * (3161649016096280178065006102562792050000000 : Int) = (3108986310539248443603440298023357736489841 : Int) * 1580824508048140089032503051281396025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P06LogArgument / pow2z q11EdgeS002G019082P06LogK) = N3.frac (3108986310539248443603440298023357736489841) (3161649016096280178065006102562792050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3161649016096280178065006102562792050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1081197369358 : Int)-1) * 3161649016096280178065006102562792050000000 < (3108986310539248443603440298023357736489841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864202604985044484254519748074738547423615 rfl
  have hInt18 : (3108986310539248443603440298023357736489841 : Int) * 1099511627776 ≤ (1081197369358 : Int) * 3161649016096280178065006102562792050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2297446411111235693810486354488053502576384 rfl
  have hBridge19 : (rup (q11EdgeS002G019082P06LogArgument / pow2z q11EdgeS002G019082P06LogK)) = N3.frac (1081197369358) 1099511627776 := root129_rup_cert (1081197369358 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P06LogUp = N3.frac (540598684679) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081197369358 : Int) * 549755813888 = (540598684679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082P06LogArgument / pow2z q11EdgeS002G019082P06LogK)) = q11EdgeS002G019082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P06LogY_exact : logCoordinate q11EdgeS002G019082P06LogDown = q11EdgeS002G019082P06LogY := by
  have hBridge1 : q11EdgeS002G019082P06LogDown = N3.frac (1081197369357) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1081197369357 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-18314258419 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082P06LogDown - (1 : Rat)) = N3.frac (-18314258419) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1081197369357 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2180708997133 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082P06LogDown + (1 : Rat)) = N3.frac (2180708997133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-18314258419 : Int) * 1099511627776 * (2180708997133 : Int) = (-18314258419 : Int) * 1099511627776 * (2180708997133 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082P06LogDown - (1 : Rat)) / (q11EdgeS002G019082P06LogDown + (1 : Rat))) = N3.frac (-18314258419) (2180708997133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082P06LogDown = ((q11EdgeS002G019082P06LogDown - (1 : Rat)) / (q11EdgeS002G019082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082P06LogDown = N3.frac (-18314258419) (2180708997133) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt23 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-18314258419 : Int) * 2180708997133 = (-18314258419 : Int) * 2180708997133 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082P06LogDown = q11EdgeS002G019082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082P06LogH0 : Rat := ((8427341703067108955851649775617949695854896872241453314114512169025201791084413147797495712360040899859479186424455478933901772 : Rat) / 8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785)
def q11EdgeS002G019082P06LogH1 : Rat := ((590720560000447089436428487517221048276932046310147975384556207154271887608793952884705269593018726467 : Rat) / 1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065)
def q11EdgeS002G019082P06LogH2 : Rat := ((74531765210078475877595007374118975383745749537263550878906691579231011050592 : Rat) / 372640051542349734907021881690718866052840069335454790795226581330625616899585)
def q11EdgeS002G019082P06LogH3 : Rat := ((2238978283864702557770011635305761323125858535229535 : Rat) / 15671988205875591044459838904849118467220352744907653)
def q11EdgeS002G019082P06LogH4 : Rat := ((52313427740497901835832628 : Rat) / 470793681287504645619749211)
def q11EdgeS002G019082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P06LogP1 : Rat := ((335412061437912379561 : Rat) / 4755491730176814602219689)
def q11EdgeS002G019082P06LogP2 : Rat := ((112501250958029908723705822614777330552721 : Rat) / 22614701595780073657229204768902046850245819256721)
def q11EdgeS002G019082P06LogP3 : Rat := ((37734276498176726695280157790728522768154527632482520473335481 : Rat) / 107544026419148552642719157775099239842089486099698352321854713226731779769)
def q11EdgeS002G019082P06LogP4 : Rat := ((12656531467121625455426925362033546158837615348849328646532497444853581535360503841 : Rat) / 511424728266177809986326075646444397459648763722700842195977880608845741963905465864674864903671841)
def q11EdgeS002G019082P06LogP5 : Rat := ((4245153310041069943430714109161038094712409532806498707009232102315943053598795234691276401988190393801 : Rat) / 2432076065877733173993181832482052943429926652672677198777942015529716351036915163579077974707074186497065991300845045077449)
def q11EdgeS002G019082P06LogP6 : Rat := ((1423875622840852451972589763621662443723208985079155795979035828816435912286730618413996702537967744048209880630717573501361 : Rat) / 11565717618442521862227424811413062665588507018223139540818758172846502161579118904343094807143588889379596440950795472254234238468702551218317693361)
theorem q11EdgeS002G019082P06LogH6_exact : hsum (q11EdgeS002G019082P06LogY ^ 2) 6 0 = q11EdgeS002G019082P06LogH6 := by
  have hBridge1 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt2 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge6 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge8 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082P06LogH5_exact : hsum (q11EdgeS002G019082P06LogY ^ 2) 5 1 = q11EdgeS002G019082P06LogH5 := by
  have hBridge1 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt2 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge6 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge8 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (335412061437912379561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4755491730176814602219689 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH6)) = q11EdgeS002G019082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P06LogY ^ 2) 5 0 q11EdgeS002G019082P06LogH6 q11EdgeS002G019082P06LogH5 q11EdgeS002G019082P06LogH6_exact hBridge32
theorem q11EdgeS002G019082P06LogH4_exact : hsum (q11EdgeS002G019082P06LogY ^ 2) 4 2 = q11EdgeS002G019082P06LogH4 := by
  have hBridge1 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt2 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge6 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge8 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P06LogH4 = N3.frac (52313427740497901835832628) (470793681287504645619749211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52310409031944960624416579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (335412061437912379561 : Int) * (1 : Int) * (52310409031944960624416579 : Int) = (335412061437912379561 : Int) * 4755491730176814602219689 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH5) = N3.frac (335412061437912379561) (52310409031944960624416579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52310409031944960624416579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (470793681287504645619749211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52310409031944960624416579 + (335412061437912379561 : Int) * 9) * (470793681287504645619749211 : Int) = (52313427740497901835832628 : Int) * 9 * 52310409031944960624416579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH5)) = N3.frac (52313427740497901835832628) (470793681287504645619749211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470793681287504645619749211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (470793681287504645619749211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52313427740497901835832628 : Int) * 470793681287504645619749211 = (52313427740497901835832628 : Int) * 470793681287504645619749211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH5)) = q11EdgeS002G019082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P06LogY ^ 2) 4 1 q11EdgeS002G019082P06LogH5 q11EdgeS002G019082P06LogH4 q11EdgeS002G019082P06LogH5_exact hBridge32
theorem q11EdgeS002G019082P06LogH3_exact : hsum (q11EdgeS002G019082P06LogY ^ 2) 3 3 = q11EdgeS002G019082P06LogH3 := by
  have hBridge1 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt2 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge6 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge8 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P06LogH3 = N3.frac (2238978283864702557770011635305761323125858535229535) (15671988205875591044459838904849118467220352744907653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P06LogH4 = N3.frac (52313427740497901835832628) (470793681287504645619749211) := rfl
  have hInt19 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (470793681287504645619749211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2238855457982227292065691272121302638174336106415379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (335412061437912379561 : Int) * (52313427740497901835832628 : Int) * (2238855457982227292065691272121302638174336106415379 : Int) = (17546554639323672045766169208383564503204116308 : Int) * 4755491730176814602219689 * 470793681287504645619749211 := rfl
  have hBridge23 : ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH4) = N3.frac (17546554639323672045766169208383564503204116308) (2238855457982227292065691272121302638174336106415379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2238855457982227292065691272121302638174336106415379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15671988205875591044459838904849118467220352744907653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2238855457982227292065691272121302638174336106415379 + (17546554639323672045766169208383564503204116308 : Int) * 7) * (15671988205875591044459838904849118467220352744907653 : Int) = (2238978283864702557770011635305761323125858535229535 : Int) * 7 * 2238855457982227292065691272121302638174336106415379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH4)) = N3.frac (2238978283864702557770011635305761323125858535229535) (15671988205875591044459838904849118467220352744907653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15671988205875591044459838904849118467220352744907653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15671988205875591044459838904849118467220352744907653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2238978283864702557770011635305761323125858535229535 : Int) * 15671988205875591044459838904849118467220352744907653 = (2238978283864702557770011635305761323125858535229535 : Int) * 15671988205875591044459838904849118467220352744907653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH4)) = q11EdgeS002G019082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P06LogY ^ 2) 3 2 q11EdgeS002G019082P06LogH4 q11EdgeS002G019082P06LogH3 q11EdgeS002G019082P06LogH4_exact hBridge32
theorem q11EdgeS002G019082P06LogH2_exact : hsum (q11EdgeS002G019082P06LogY ^ 2) 2 4 = q11EdgeS002G019082P06LogH2 := by
  have hBridge1 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt2 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge6 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge8 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P06LogH2 = N3.frac (74531765210078475877595007374118975383745749537263550878906691579231011050592) (372640051542349734907021881690718866052840069335454790795226581330625616899585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P06LogH3 = N3.frac (2238978283864702557770011635305761323125858535229535) (15671988205875591044459838904849118467220352744907653) := rfl
  have hInt19 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15671988205875591044459838904849118467220352744907653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74528010308469946981404376338143773210568013867090958159045316266125123379917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (335412061437912379561 : Int) * (2238978283864702557770011635305761323125858535229535 : Int) * (74528010308469946981404376338143773210568013867090958159045316266125123379917 : Int) = (750980321705779238126207195040434635547134034518543972275062621177534135 : Int) * 4755491730176814602219689 * 15671988205875591044459838904849118467220352744907653 := rfl
  have hBridge23 : ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH3) = N3.frac (750980321705779238126207195040434635547134034518543972275062621177534135) (74528010308469946981404376338143773210568013867090958159045316266125123379917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74528010308469946981404376338143773210568013867090958159045316266125123379917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (372640051542349734907021881690718866052840069335454790795226581330625616899585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74528010308469946981404376338143773210568013867090958159045316266125123379917 + (750980321705779238126207195040434635547134034518543972275062621177534135 : Int) * 5) * (372640051542349734907021881690718866052840069335454790795226581330625616899585 : Int) = (74531765210078475877595007374118975383745749537263550878906691579231011050592 : Int) * 5 * 74528010308469946981404376338143773210568013867090958159045316266125123379917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH3)) = N3.frac (74531765210078475877595007374118975383745749537263550878906691579231011050592) (372640051542349734907021881690718866052840069335454790795226581330625616899585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (372640051542349734907021881690718866052840069335454790795226581330625616899585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372640051542349734907021881690718866052840069335454790795226581330625616899585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74531765210078475877595007374118975383745749537263550878906691579231011050592 : Int) * 372640051542349734907021881690718866052840069335454790795226581330625616899585 = (74531765210078475877595007374118975383745749537263550878906691579231011050592 : Int) * 372640051542349734907021881690718866052840069335454790795226581330625616899585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH3)) = q11EdgeS002G019082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P06LogY ^ 2) 2 3 q11EdgeS002G019082P06LogH3 q11EdgeS002G019082P06LogH2 q11EdgeS002G019082P06LogH3_exact hBridge32
theorem q11EdgeS002G019082P06LogH1_exact : hsum (q11EdgeS002G019082P06LogY ^ 2) 1 5 = q11EdgeS002G019082P06LogH1 := by
  have hBridge1 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt2 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge6 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge8 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P06LogH1 = N3.frac (590720560000447089436428487517221048276932046310147975384556207154271887608793952884705269593018726467) (1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P06LogH2 = N3.frac (74531765210078475877595007374118975383745749537263550878906691579231011050592) (372640051542349734907021881690718866052840069335454790795226581330625616899585) := rfl
  have hInt19 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (372640051542349734907021881690718866052840069335454790795226581330625616899585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (335412061437912379561 : Int) * (74531765210078475877595007374118975383745749537263550878906691579231011050592 : Int) * (1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 : Int) = (24998853011718902221870145577769211037724210428502648201755051055055640483139811005800629277750112 : Int) * 4755491730176814602219689 * 372640051542349734907021881690718866052840069335454790795226581330625616899585 := rfl
  have hBridge23 : ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH2) = N3.frac (24998853011718902221870145577769211037724210428502648201755051055055640483139811005800629277750112) (1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 + (24998853011718902221870145577769211037724210428502648201755051055055640483139811005800629277750112 : Int) * 3) * (1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 : Int) = (590720560000447089436428487517221048276932046310147975384556207154271887608793952884705269593018726467 : Int) * 3 * 1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH2)) = N3.frac (590720560000447089436428487517221048276932046310147975384556207154271887608793952884705269593018726467) (1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (590720560000447089436428487517221048276932046310147975384556207154271887608793952884705269593018726467 : Int) * 1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 = (590720560000447089436428487517221048276932046310147975384556207154271887608793952884705269593018726467 : Int) * 1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH2)) = q11EdgeS002G019082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P06LogY ^ 2) 1 4 q11EdgeS002G019082P06LogH2 q11EdgeS002G019082P06LogH1 q11EdgeS002G019082P06LogH2_exact hBridge32
theorem q11EdgeS002G019082P06LogH0_exact : hsum (q11EdgeS002G019082P06LogY ^ 2) 0 6 = q11EdgeS002G019082P06LogH0 := by
  have hBridge1 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt2 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge6 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge8 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P06LogH0 = N3.frac (8427341703067108955851649775617949695854896872241453314114512169025201791084413147797495712360040899859479186424455478933901772) (8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P06LogH1 = N3.frac (590720560000447089436428487517221048276932046310147975384556207154271887608793952884705269593018726467) (1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065) := rfl
  have hInt19 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (335412061437912379561 : Int) * (590720560000447089436428487517221048276932046310147975384556207154271887608793952884705269593018726467 : Int) * (8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 : Int) = (198134800763507965274726067636246870201020730626820348943085214734634741502105995990530000028843647145526567027397740540987 : Int) * 4755491730176814602219689 * 1772086683442306111602619852114929837197682966299158418209063356309650495904932439221098406891222929065 := rfl
  have hBridge23 : ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH1) = N3.frac (198134800763507965274726067636246870201020730626820348943085214734634741502105995990530000028843647145526567027397740540987) (8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 + (198134800763507965274726067636246870201020730626820348943085214734634741502105995990530000028843647145526567027397740540987 : Int) * 1) * (8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 : Int) = (8427341703067108955851649775617949695854896872241453314114512169025201791084413147797495712360040899859479186424455478933901772 : Int) * 1 * 8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH1)) = N3.frac (8427341703067108955851649775617949695854896872241453314114512169025201791084413147797495712360040899859479186424455478933901772) (8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8427341703067108955851649775617949695854896872241453314114512169025201791084413147797495712360040899859479186424455478933901772 : Int) * 8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 = (8427341703067108955851649775617949695854896872241453314114512169025201791084413147797495712360040899859479186424455478933901772 : Int) * 8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P06LogY ^ 2) * q11EdgeS002G019082P06LogH1)) = q11EdgeS002G019082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P06LogY ^ 2) 0 5 q11EdgeS002G019082P06LogH1 q11EdgeS002G019082P06LogH0 q11EdgeS002G019082P06LogH1_exact hBridge32
theorem q11EdgeS002G019082P06LogP0_exact : (q11EdgeS002G019082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P06LogP0 := by
  have hBridge1 : q11EdgeS002G019082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082P06LogP1_exact : (q11EdgeS002G019082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P06LogP1 := by
  have hBridge1 : q11EdgeS002G019082P06LogP1 = N3.frac (335412061437912379561) (4755491730176814602219689) := rfl
  have hBridge2 : q11EdgeS002G019082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt4 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge8 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge10 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (335412061437912379561 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 1 * 4755491730176814602219689 := rfl
  have hBridge15 : (q11EdgeS002G019082P06LogP0 * (q11EdgeS002G019082P06LogY ^ 2)) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (335412061437912379561 : Int) * 4755491730176814602219689 = (335412061437912379561 : Int) * 4755491730176814602219689 := rfl
  have hBridge19 : (q11EdgeS002G019082P06LogP0 * (q11EdgeS002G019082P06LogY ^ 2)) = q11EdgeS002G019082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P06LogY ^ 2) 0 q11EdgeS002G019082P06LogP0 q11EdgeS002G019082P06LogP1 q11EdgeS002G019082P06LogP0_exact hBridge19
theorem q11EdgeS002G019082P06LogP2_exact : (q11EdgeS002G019082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P06LogP2 := by
  have hBridge1 : q11EdgeS002G019082P06LogP2 = N3.frac (112501250958029908723705822614777330552721) (22614701595780073657229204768902046850245819256721) := rfl
  have hBridge2 : q11EdgeS002G019082P06LogP1 = N3.frac (335412061437912379561) (4755491730176814602219689) := rfl
  have hBridge3 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt4 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge8 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge10 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge9.trans hBridge8
  have hInt11 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22614701595780073657229204768902046850245819256721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (335412061437912379561 : Int) * (335412061437912379561 : Int) * (22614701595780073657229204768902046850245819256721 : Int) = (112501250958029908723705822614777330552721 : Int) * 4755491730176814602219689 * 4755491730176814602219689 := rfl
  have hBridge15 : (q11EdgeS002G019082P06LogP1 * (q11EdgeS002G019082P06LogY ^ 2)) = N3.frac (112501250958029908723705822614777330552721) (22614701595780073657229204768902046850245819256721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22614701595780073657229204768902046850245819256721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22614701595780073657229204768902046850245819256721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112501250958029908723705822614777330552721 : Int) * 22614701595780073657229204768902046850245819256721 = (112501250958029908723705822614777330552721 : Int) * 22614701595780073657229204768902046850245819256721 := rfl
  have hBridge19 : (q11EdgeS002G019082P06LogP1 * (q11EdgeS002G019082P06LogY ^ 2)) = q11EdgeS002G019082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P06LogY ^ 2) 1 q11EdgeS002G019082P06LogP1 q11EdgeS002G019082P06LogP2 q11EdgeS002G019082P06LogP1_exact hBridge19
theorem q11EdgeS002G019082P06LogP3_exact : (q11EdgeS002G019082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P06LogP3 := by
  have hBridge1 : q11EdgeS002G019082P06LogP3 = N3.frac (37734276498176726695280157790728522768154527632482520473335481) (107544026419148552642719157775099239842089486099698352321854713226731779769) := rfl
  have hBridge2 : q11EdgeS002G019082P06LogP2 = N3.frac (112501250958029908723705822614777330552721) (22614701595780073657229204768902046850245819256721) := rfl
  have hBridge3 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt4 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge8 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge10 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge9.trans hBridge8
  have hInt11 : (22614701595780073657229204768902046850245819256721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107544026419148552642719157775099239842089486099698352321854713226731779769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112501250958029908723705822614777330552721 : Int) * (335412061437912379561 : Int) * (107544026419148552642719157775099239842089486099698352321854713226731779769 : Int) = (37734276498176726695280157790728522768154527632482520473335481 : Int) * 22614701595780073657229204768902046850245819256721 * 4755491730176814602219689 := rfl
  have hBridge15 : (q11EdgeS002G019082P06LogP2 * (q11EdgeS002G019082P06LogY ^ 2)) = N3.frac (37734276498176726695280157790728522768154527632482520473335481) (107544026419148552642719157775099239842089486099698352321854713226731779769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107544026419148552642719157775099239842089486099698352321854713226731779769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107544026419148552642719157775099239842089486099698352321854713226731779769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37734276498176726695280157790728522768154527632482520473335481 : Int) * 107544026419148552642719157775099239842089486099698352321854713226731779769 = (37734276498176726695280157790728522768154527632482520473335481 : Int) * 107544026419148552642719157775099239842089486099698352321854713226731779769 := rfl
  have hBridge19 : (q11EdgeS002G019082P06LogP2 * (q11EdgeS002G019082P06LogY ^ 2)) = q11EdgeS002G019082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P06LogY ^ 2) 2 q11EdgeS002G019082P06LogP2 q11EdgeS002G019082P06LogP3 q11EdgeS002G019082P06LogP2_exact hBridge19
theorem q11EdgeS002G019082P06LogP4_exact : (q11EdgeS002G019082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P06LogP4 := by
  have hBridge1 : q11EdgeS002G019082P06LogP4 = N3.frac (12656531467121625455426925362033546158837615348849328646532497444853581535360503841) (511424728266177809986326075646444397459648763722700842195977880608845741963905465864674864903671841) := rfl
  have hBridge2 : q11EdgeS002G019082P06LogP3 = N3.frac (37734276498176726695280157790728522768154527632482520473335481) (107544026419148552642719157775099239842089486099698352321854713226731779769) := rfl
  have hBridge3 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt4 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge8 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge10 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge9.trans hBridge8
  have hInt11 : (107544026419148552642719157775099239842089486099698352321854713226731779769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (511424728266177809986326075646444397459648763722700842195977880608845741963905465864674864903671841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37734276498176726695280157790728522768154527632482520473335481 : Int) * (335412061437912379561 : Int) * (511424728266177809986326075646444397459648763722700842195977880608845741963905465864674864903671841 : Int) = (12656531467121625455426925362033546158837615348849328646532497444853581535360503841 : Int) * 107544026419148552642719157775099239842089486099698352321854713226731779769 * 4755491730176814602219689 := rfl
  have hBridge15 : (q11EdgeS002G019082P06LogP3 * (q11EdgeS002G019082P06LogY ^ 2)) = N3.frac (12656531467121625455426925362033546158837615348849328646532497444853581535360503841) (511424728266177809986326075646444397459648763722700842195977880608845741963905465864674864903671841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (511424728266177809986326075646444397459648763722700842195977880608845741963905465864674864903671841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (511424728266177809986326075646444397459648763722700842195977880608845741963905465864674864903671841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12656531467121625455426925362033546158837615348849328646532497444853581535360503841 : Int) * 511424728266177809986326075646444397459648763722700842195977880608845741963905465864674864903671841 = (12656531467121625455426925362033546158837615348849328646532497444853581535360503841 : Int) * 511424728266177809986326075646444397459648763722700842195977880608845741963905465864674864903671841 := rfl
  have hBridge19 : (q11EdgeS002G019082P06LogP3 * (q11EdgeS002G019082P06LogY ^ 2)) = q11EdgeS002G019082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P06LogY ^ 2) 3 q11EdgeS002G019082P06LogP3 q11EdgeS002G019082P06LogP4 q11EdgeS002G019082P06LogP3_exact hBridge19
theorem q11EdgeS002G019082P06LogP5_exact : (q11EdgeS002G019082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P06LogP5 := by
  have hBridge1 : q11EdgeS002G019082P06LogP5 = N3.frac (4245153310041069943430714109161038094712409532806498707009232102315943053598795234691276401988190393801) (2432076065877733173993181832482052943429926652672677198777942015529716351036915163579077974707074186497065991300845045077449) := rfl
  have hBridge2 : q11EdgeS002G019082P06LogP4 = N3.frac (12656531467121625455426925362033546158837615348849328646532497444853581535360503841) (511424728266177809986326075646444397459648763722700842195977880608845741963905465864674864903671841) := rfl
  have hBridge3 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt4 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge8 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge10 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge9.trans hBridge8
  have hInt11 : (511424728266177809986326075646444397459648763722700842195977880608845741963905465864674864903671841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2432076065877733173993181832482052943429926652672677198777942015529716351036915163579077974707074186497065991300845045077449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12656531467121625455426925362033546158837615348849328646532497444853581535360503841 : Int) * (335412061437912379561 : Int) * (2432076065877733173993181832482052943429926652672677198777942015529716351036915163579077974707074186497065991300845045077449 : Int) = (4245153310041069943430714109161038094712409532806498707009232102315943053598795234691276401988190393801 : Int) * 511424728266177809986326075646444397459648763722700842195977880608845741963905465864674864903671841 * 4755491730176814602219689 := rfl
  have hBridge15 : (q11EdgeS002G019082P06LogP4 * (q11EdgeS002G019082P06LogY ^ 2)) = N3.frac (4245153310041069943430714109161038094712409532806498707009232102315943053598795234691276401988190393801) (2432076065877733173993181832482052943429926652672677198777942015529716351036915163579077974707074186497065991300845045077449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2432076065877733173993181832482052943429926652672677198777942015529716351036915163579077974707074186497065991300845045077449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2432076065877733173993181832482052943429926652672677198777942015529716351036915163579077974707074186497065991300845045077449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4245153310041069943430714109161038094712409532806498707009232102315943053598795234691276401988190393801 : Int) * 2432076065877733173993181832482052943429926652672677198777942015529716351036915163579077974707074186497065991300845045077449 = (4245153310041069943430714109161038094712409532806498707009232102315943053598795234691276401988190393801 : Int) * 2432076065877733173993181832482052943429926652672677198777942015529716351036915163579077974707074186497065991300845045077449 := rfl
  have hBridge19 : (q11EdgeS002G019082P06LogP4 * (q11EdgeS002G019082P06LogY ^ 2)) = q11EdgeS002G019082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P06LogY ^ 2) 4 q11EdgeS002G019082P06LogP4 q11EdgeS002G019082P06LogP5 q11EdgeS002G019082P06LogP4_exact hBridge19
theorem q11EdgeS002G019082P06LogP6_exact : (q11EdgeS002G019082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P06LogP6 := by
  have hBridge1 : q11EdgeS002G019082P06LogP6 = N3.frac (1423875622840852451972589763621662443723208985079155795979035828816435912286730618413996702537967744048209880630717573501361) (11565717618442521862227424811413062665588507018223139540818758172846502161579118904343094807143588889379596440950795472254234238468702551218317693361) := rfl
  have hBridge2 : q11EdgeS002G019082P06LogP5 = N3.frac (4245153310041069943430714109161038094712409532806498707009232102315943053598795234691276401988190393801) (2432076065877733173993181832482052943429926652672677198777942015529716351036915163579077974707074186497065991300845045077449) := rfl
  have hBridge3 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hInt4 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge8 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge10 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge9.trans hBridge8
  have hInt11 : (2432076065877733173993181832482052943429926652672677198777942015529716351036915163579077974707074186497065991300845045077449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11565717618442521862227424811413062665588507018223139540818758172846502161579118904343094807143588889379596440950795472254234238468702551218317693361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4245153310041069943430714109161038094712409532806498707009232102315943053598795234691276401988190393801 : Int) * (335412061437912379561 : Int) * (11565717618442521862227424811413062665588507018223139540818758172846502161579118904343094807143588889379596440950795472254234238468702551218317693361 : Int) = (1423875622840852451972589763621662443723208985079155795979035828816435912286730618413996702537967744048209880630717573501361 : Int) * 2432076065877733173993181832482052943429926652672677198777942015529716351036915163579077974707074186497065991300845045077449 * 4755491730176814602219689 := rfl
  have hBridge15 : (q11EdgeS002G019082P06LogP5 * (q11EdgeS002G019082P06LogY ^ 2)) = N3.frac (1423875622840852451972589763621662443723208985079155795979035828816435912286730618413996702537967744048209880630717573501361) (11565717618442521862227424811413062665588507018223139540818758172846502161579118904343094807143588889379596440950795472254234238468702551218317693361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11565717618442521862227424811413062665588507018223139540818758172846502161579118904343094807143588889379596440950795472254234238468702551218317693361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11565717618442521862227424811413062665588507018223139540818758172846502161579118904343094807143588889379596440950795472254234238468702551218317693361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1423875622840852451972589763621662443723208985079155795979035828816435912286730618413996702537967744048209880630717573501361 : Int) * 11565717618442521862227424811413062665588507018223139540818758172846502161579118904343094807143588889379596440950795472254234238468702551218317693361 = (1423875622840852451972589763621662443723208985079155795979035828816435912286730618413996702537967744048209880630717573501361 : Int) * 11565717618442521862227424811413062665588507018223139540818758172846502161579118904343094807143588889379596440950795472254234238468702551218317693361 := rfl
  have hBridge19 : (q11EdgeS002G019082P06LogP5 * (q11EdgeS002G019082P06LogY ^ 2)) = q11EdgeS002G019082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P06LogY ^ 2) 5 q11EdgeS002G019082P06LogP5 q11EdgeS002G019082P06LogP6 q11EdgeS002G019082P06LogP5_exact hBridge19
def q11EdgeS002G019082P06LogPositive : QI := ⟨((743654883433 : Rat) / 1099511627776), ((743654883435 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P06LogPositive_exact : logPos q11EdgeS002G019082P06LogArgument q11EdgeS002G019082P06LogK = q11EdgeS002G019082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082P06LogArgument q11EdgeS002G019082P06LogK q11EdgeS002G019082P06LogDown q11EdgeS002G019082P06LogUp q11EdgeS002G019082P06LogY q11EdgeS002G019082P06LogH0 q11EdgeS002G019082P06LogP6 q11EdgeS002G019082P06LogPositive
    q11EdgeS002G019082P06LogDown_exact q11EdgeS002G019082P06LogUp_exact q11EdgeS002G019082P06LogY_exact q11EdgeS002G019082P06LogH0_exact q11EdgeS002G019082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P06LogDown = N3.frac (1081197369357) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082P06LogUp = N3.frac (540598684679) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082P06LogY = N3.frac (-18314258419) (2180708997133) := rfl
  have hBridge7 : q11EdgeS002G019082P06LogH0 = N3.frac (8427341703067108955851649775617949695854896872241453314114512169025201791084413147797495712360040899859479186424455478933901772) (8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785) := rfl
  have hBridge8 : q11EdgeS002G019082P06LogP6 = N3.frac (1423875622840852451972589763621662443723208985079155795979035828816435912286730618413996702537967744048209880630717573501361) (11565717618442521862227424811413062665588507018223139540818758172846502161579118904343094807143588889379596440950795472254234238468702551218317693361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1081197369357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081197369356 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2180708997133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2180708997132 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-18314258419 : Int) * 1 < (0 : Int) * 2180708997133 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18314258418 rfl
  have hBridge16 : q11EdgeS002G019082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G019082P06LogY) = N3.frac (18314258419) (2180708997133) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-18314258419) (2180708997133))
  have hInt18 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-18314258419 : Int) * (8427341703067108955851649775617949695854896872241453314114512169025201791084413147797495712360040899859479186424455478933901772 : Int) * (18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405 : Int) = (-154340513735186598316696376218150496144829034444824803758817156021647752925541592631724577157206281409435802606929354262555887672370018468 : Int) * 2180708997133 * 8427143568266345447886375049550313448984695851510826493765569083810467156342911041801505182360012056212333659857428081193360785 := rfl
  have hBridge22 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogH0) = N3.frac (-154340513735186598316696376218150496144829034444824803758817156021647752925541592631724577157206281409435802606929354262555887672370018468) (18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-154340513735186598316696376218150496144829034444824803758817156021647752925541592631724577157206281409435802606929354262555887672370018468 : Int) * (18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405 : Int) = (-308681027470373196633392752436300992289658068889649607517634312043295505851083185263449154314412562818871605213858708525111775344740036936 : Int) * 1 * 18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogH0)) = N3.frac (-308681027470373196633392752436300992289658068889649607517634312043295505851083185263449154314412562818871605213858708525111775344740036936) (18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11565717618442521862227424811413062665588507018223139540818758172846502161579118904343094807143588889379596440950795472254234238468702551218317693361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25221464468837260995581395154065741538091596888960114783673592252822543200724117109523792035039635771289421029298065247298128272983956310074976144428656122134013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18314258419 : Int) * (1423875622840852451972589763621662443723208985079155795979035828816435912286730618413996702537967744048209880630717573501361 : Int) * (25221464468837260995581395154065741538091596888960114783673592252822543200724117109523792035039635771289421029298065247298128272983956310074976144428656122134013 : Int) = (26077226113221950715675795235641251340733893860682374417921703275404054212171201770273615536894214423585364948220104350508552002208259 : Int) * 2180708997133 * 11565717618442521862227424811413062665588507018223139540818758172846502161579118904343094807143588889379596440950795472254234238468702551218317693361 := rfl
  have hBridge32 : ((-q11EdgeS002G019082P06LogY) * q11EdgeS002G019082P06LogP6) = N3.frac (26077226113221950715675795235641251340733893860682374417921703275404054212171201770273615536894214423585364948220104350508552002208259) (25221464468837260995581395154065741538091596888960114783673592252822543200724117109523792035039635771289421029298065247298128272983956310074976144428656122134013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2180708997133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-18314258419 : Int) * (-18314258419 : Int) * (4755491730176814602219689 : Int) = (335412061437912379561 : Int) * 2180708997133 * 2180708997133 := rfl
  have hBridge37 : (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) = N3.frac (335412061437912379561) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G019082P06LogY ^ 2) = (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogY) := pow_two q11EdgeS002G019082P06LogY
  have hBridge39 : (q11EdgeS002G019082P06LogY ^ 2) = N3.frac (335412061437912379561) (4755491730176814602219689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4755491730176814602219689 - (335412061437912379561 : Int) * 1) * (4755491730176814602219689 : Int) = (4755156318115376689840128 : Int) * 1 * 4755491730176814602219689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G019082P06LogY ^ 2)) = N3.frac (4755156318115376689840128) (4755491730176814602219689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25221464468837260995581395154065741538091596888960114783673592252822543200724117109523792035039635771289421029298065247298128272983956310074976144428656122134013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4755491730176814602219689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25219685560604429050239307240222180376440319184638320798882103149265027552965635901023158504329912738550227162666235816126499279999778892381711037170373441355776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4755156318115376689840128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (26077226113221950715675795235641251340733893860682374417921703275404054212171201770273615536894214423585364948220104350508552002208259 : Int) * 4755491730176814602219689 * (25219685560604429050239307240222180376440319184638320798882103149265027552965635901023158504329912738550227162666235816126499279999778892381711037170373441355776 : Int) = (26077226113221950715675795235641251340733893860682374417921703275404054212171201770273615536894214423585364948220104350508552002208259 : Int) * 25221464468837260995581395154065741538091596888960114783673592252822543200724117109523792035039635771289421029298065247298128272983956310074976144428656122134013 * (4755156318115376689840128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G019082P06LogY) * q11EdgeS002G019082P06LogP6) / ((1 : Rat) - (q11EdgeS002G019082P06LogY ^ 2))) = N3.frac (26077226113221950715675795235641251340733893860682374417921703275404054212171201770273615536894214423585364948220104350508552002208259) (25219685560604429050239307240222180376440319184638320798882103149265027552965635901023158504329912738550227162666235816126499279999778892381711037170373441355776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25219685560604429050239307240222180376440319184638320798882103149265027552965635901023158504329912738550227162666235816126499279999778892381711037170373441355776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12609842780302214525119653620111090188220159592319160399441051574632513776482817950511579252164956369275113581333117908063249639999889446190855518585186720677888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (26077226113221950715675795235641251340733893860682374417921703275404054212171201770273615536894214423585364948220104350508552002208259 : Int) * (12609842780302214525119653620111090188220159592319160399441051574632513776482817950511579252164956369275113581333117908063249639999889446190855518585186720677888 : Int) = (26077226113221950715675795235641251340733893860682374417921703275404054212171201770273615536894214423585364948220104350508552002208259 : Int) * 1 * 25219685560604429050239307240222180376440319184638320798882103149265027552965635901023158504329912738550227162666235816126499279999778892381711037170373441355776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G019082P06LogY) * q11EdgeS002G019082P06LogP6) / ((1 : Rat) - (q11EdgeS002G019082P06LogY ^ 2)))) = N3.frac (26077226113221950715675795235641251340733893860682374417921703275404054212171201770273615536894214423585364948220104350508552002208259) (12609842780302214525119653620111090188220159592319160399441051574632513776482817950511579252164956369275113581333117908063249639999889446190855518585186720677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G019082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G019082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G019082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G019082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((540598684679 : Int) * 1099511627776 - (1081197369357 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G019082P06LogUp - q11EdgeS002G019082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081197369357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1081197369357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1081197369357 : Int) = (1 : Int) * 1099511627776 * (1081197369357 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G019082P06LogUp - q11EdgeS002G019082P06LogDown) / q11EdgeS002G019082P06LogDown) = N3.frac (1) (1081197369357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12609842780302214525119653620111090188220159592319160399441051574632513776482817950511579252164956369275113581333117908063249639999889446190855518585186720677888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-308681027470373196633392752436300992289658068889649607517634312043295505851083185263449154314412562818871605213858708525111775344740036936 : Int) * 12609842780302214525119653620111090188220159592319160399441051574632513776482817950511579252164956369275113581333117908063249639999889446190855518585186720677888 - (26077226113221950715675795235641251340733893860682374417921703275404054212171201770273615536894214423585364948220104350508552002208259 : Int) * 18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405) * (2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520 : Int) = (-34948250906145029975121793726347619433758842623575178951631390923757196909965767408772531211403826602543225446512913328118923673377820593787379888012012332338159 : Int) * 18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405 * 12609842780302214525119653620111090188220159592319160399441051574632513776482817950511579252164956369275113581333117908063249639999889446190855518585186720677888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P06LogY) * q11EdgeS002G019082P06LogP6) / ((1 : Rat) - (q11EdgeS002G019082P06LogY ^ 2))))) = N3.frac (-34948250906145029975121793726347619433758842623575178951631390923757196909965767408772531211403826602543225446512913328118923673377820593787379888012012332338159) (2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G019082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (198423772692667522110437664729912746530182488702074190703179694158016660034147735770646150265428333371199964611050076945346468982694793569707027489333706752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34948250906145029975121793726347619433758842623575178951631390923757196909965767408772531211403826602543225446512913328118923673377820593787379888012012332338159 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520) * (198423772692667522110437664729912746530182488702074190703179694158016660034147735770646150265428333371199964611050076945346468982694793569707027489333706752000000000000000000000 : Int) = (134203953668738763565627187580954100341627978326184488794739053454629240399153744940505274615078514670782711599282330320063107576714740415641925636242868825616942606912519974209 : Int) * 2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P06LogY) * q11EdgeS002G019082P06LogP6) / ((1 : Rat) - (q11EdgeS002G019082P06LogY ^ 2))))) + ((q11EdgeS002G019082P06LogK : Rat) * L2.lo)) = N3.frac (134203953668738763565627187580954100341627978326184488794739053454629240399153744940505274615078514670782711599282330320063107576714740415641925636242868825616942606912519974209) (198423772692667522110437664729912746530182488702074190703179694158016660034147735770646150265428333371199964611050076945346468982694793569707027489333706752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12609842780302214525119653620111090188220159592319160399441051574632513776482817950511579252164956369275113581333117908063249639999889446190855518585186720677888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-308681027470373196633392752436300992289658068889649607517634312043295505851083185263449154314412562818871605213858708525111775344740036936 : Int) * 12609842780302214525119653620111090188220159592319160399441051574632513776482817950511579252164956369275113581333117908063249639999889446190855518585186720677888 + (26077226113221950715675795235641251340733893860682374417921703275404054212171201770273615536894214423585364948220104350508552002208259 : Int) * 18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405) * (2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520 : Int) = (-34948250906145029975121785120863002070515106450562751190018448481572222884782209494610450328065936586046641256219786153028163890207387681152944220189851603612689 : Int) * 18377147799449913305095236648839577223961218447413199926111480833561353458756783857820792607874204173264587357893271530699846295315199629405 * 12609842780302214525119653620111090188220159592319160399441051574632513776482817950511579252164956369275113581333117908063249639999889446190855518585186720677888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P06LogY) * q11EdgeS002G019082P06LogP6) / ((1 : Rat) - (q11EdgeS002G019082P06LogY ^ 2))))) = N3.frac (-34948250906145029975121785120863002070515106450562751190018448481572222884782209494610450328065936586046641256219786153028163890207387681152944220189851603612689) (2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1081197369357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34948250906145029975121785120863002070515106450562751190018448481572222884782209494610450328065936586046641256219786153028163890207387681152944220189851603612689 : Int) * 1081197369357 + (1 : Int) * 2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520) * (2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520 : Int) = (-34948250904220659718850041256532778855041817416752345989464962109455293625986888630552987556561637478581662750925812935331575122321887951949609139473519841293329 : Int) * 2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520 * 1081197369357 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P06LogY) * q11EdgeS002G019082P06LogP6) / ((1 : Rat) - (q11EdgeS002G019082P06LogY ^ 2))))) + ((q11EdgeS002G019082P06LogUp - q11EdgeS002G019082P06LogDown) / q11EdgeS002G019082P06LogDown)) = N3.frac (-34948250904220659718850041256532778855041817416752345989464962109455293625986888630552987556561637478581662750925812935331575122321887951949609139473519841293329) (2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G019082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (198423772692667522110437664729912746530182488702074190703179694158016660034147735770646150265428333371199964611050076945346468982694793569707027489333706752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34948250904220659718850041256532778855041817416752345989464962109455293625986888630552987556561637478581662750925812935331575122321887951949609139473519841293329 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520) * (198423772692667522110437664729912746530182488702074190703179694158016660034147735770646150265428333371199964611050076945346468982694793569707027489333706752000000000000000000000 : Int) = (134203953668922285814691859719985005681380344206591933066134045820183531623622610553301477124764207847604989934109211556494014091070962291468590268957948538452857329409177899711 : Int) * 2080624058749865396644742847318329881056326332732661465907773509814364773119664961834410576607217800930393740919964454830436190599981758621491160566555808911851520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P06LogY) * q11EdgeS002G019082P06LogP6) / ((1 : Rat) - (q11EdgeS002G019082P06LogY ^ 2))))) + ((q11EdgeS002G019082P06LogUp - q11EdgeS002G019082P06LogDown) / q11EdgeS002G019082P06LogDown)) + ((q11EdgeS002G019082P06LogK : Rat) * L2.hi)) = N3.frac (134203953668922285814691859719985005681380344206591933066134045820183531623622610553301477124764207847604989934109211556494014091070962291468590268957948538452857329409177899711) (198423772692667522110437664729912746530182488702074190703179694158016660034147735770646150265428333371199964611050076945346468982694793569707027489333706752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (198423772692667522110437664729912746530182488702074190703179694158016660034147735770646150265428333371199964611050076945346468982694793569707027489333706752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (743654883433 : Int) * 198423772692667522110437664729912746530182488702074190703179694158016660034147735770646150265428333371199964611050076945346468982694793569707027489333706752000000000000000000000 ≤ (134203953668738763565627187580954100341627978326184488794739053454629240399153744940505274615078514670782711599282330320063107576714740415641925636242868825616942606912519974209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188090324089879102159735692601282291288333405295061247524401873673829828400531469211560236741422376361901089089797379594576222519270980715156817829765013554753746476651128029184 rfl
  have hInt115 : (134203953668738763565627187580954100341627978326184488794739053454629240399153744940505274615078514670782711599282330320063107576714740415641925636242868825616942606912519974209 : Int) * 1099511627776 < ((743654883433 : Int)+1) * 198423772692667522110437664729912746530182488702074190703179694158016660034147735770646150265428333371199964611050076945346468982694793569707027489333706752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10333448602788419950701972128630455241849083407012943178777820484186831633616266559085913524005957009298875521252697350770246463423812854550209659568693197246253523348871970815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P06LogY) * q11EdgeS002G019082P06LogP6) / ((1 : Rat) - (q11EdgeS002G019082P06LogY ^ 2))))) + ((q11EdgeS002G019082P06LogK : Rat) * L2.lo))) = N3.frac (743654883433) 1099511627776 := root129_rdn_cert (743654883433 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (198423772692667522110437664729912746530182488702074190703179694158016660034147735770646150265428333371199964611050076945346468982694793569707027489333706752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((743654883435 : Int)-1) * 198423772692667522110437664729912746530182488702074190703179694158016660034147735770646150265428333371199964611050076945346468982694793569707027489333706752000000000000000000000 < (134203953668922285814691859719985005681380344206591933066134045820183531623622610553301477124764207847604989934109211556494014091070962291468590268957948538452857329409177899711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191451398199421737130924541153463674672063313542501426926913756233527799324128089816766997462753889977144063908324836804321580940172363086856267822242544528977428865206489972735 rfl
  have hInt119 : (134203953668922285814691859719985005681380344206591933066134045820183531623622610553301477124764207847604989934109211556494014091070962291468590268957948538452857329409177899711 : Int) * 1099511627776 ≤ (743654883435 : Int) * 198423772692667522110437664729912746530182488702074190703179694158016660034147735770646150265428333371199964611050076945346468982694793569707027489333706752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6972374493245784979513123576449071858119175159572763776265937924488860710019645953879152802674443394055900702725240141024888042522430482850759667091162223022571134793510027264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P06LogY) * q11EdgeS002G019082P06LogP6) / ((1 : Rat) - (q11EdgeS002G019082P06LogY ^ 2))))) + ((q11EdgeS002G019082P06LogUp - q11EdgeS002G019082P06LogDown) / q11EdgeS002G019082P06LogDown)) + ((q11EdgeS002G019082P06LogK : Rat) * L2.hi))) = N3.frac (743654883435) 1099511627776 := root129_rup_cert (743654883435 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G019082P06LogPositive.lo = N3.frac (743654883433) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G019082P06LogPositive.hi = N3.frac (743654883435) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (743654883433 : Int) * 1099511627776 = (743654883433 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P06LogY) * q11EdgeS002G019082P06LogP6) / ((1 : Rat) - (q11EdgeS002G019082P06LogY ^ 2))))) + ((q11EdgeS002G019082P06LogK : Rat) * L2.lo))) = q11EdgeS002G019082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (743654883435 : Int) * 1099511627776 = (743654883435 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G019082P06LogY * q11EdgeS002G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P06LogY) * q11EdgeS002G019082P06LogP6) / ((1 : Rat) - (q11EdgeS002G019082P06LogY ^ 2))))) + ((q11EdgeS002G019082P06LogUp - q11EdgeS002G019082P06LogDown) / q11EdgeS002G019082P06LogDown)) + ((q11EdgeS002G019082P06LogK : Rat) * L2.hi))) = q11EdgeS002G019082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G019082P06LogValue : QI := ⟨((743654883433 : Rat) / 1099511627776), ((743654883435 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P06LogValue_exact : logI q11EdgeS002G019082P06LogArgument = q11EdgeS002G019082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082P06LogArgument q11EdgeS002G019082P06LogK q11EdgeS002G019082P06LogPositive q11EdgeS002G019082P06LogValue q11EdgeS002G019082P06LogK_exact q11EdgeS002G019082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P06LogArgument = N3.frac (3108986310539248443603440298023357736489841) (1580824508048140089032503051281396025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt7 : (0 : Int) * 1580824508048140089032503051281396025000000 < (3108986310539248443603440298023357736489841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3108986310539248443603440298023357736489840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P06LogPositive.lo = N3.frac (743654883433) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G019082P06LogPositive.hi = N3.frac (743654883435) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082P06LogValue.lo = N3.frac (743654883433) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G019082P06LogValue.hi = N3.frac (743654883435) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (743654883433 : Int) * 1099511627776 = (743654883433 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G019082P06LogPositive.lo = q11EdgeS002G019082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (743654883435 : Int) * 1099511627776 = (743654883435 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082P06LogPositive.hi = q11EdgeS002G019082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082P06AtanMagnitude : Rat := ((1749593834712050285721 : Rat) / 218878331675000000000)
def q11EdgeS002G019082P06AtanReduced : Rat := ((218878331675000000000 : Rat) / 1749593834712050285721)
def q11EdgeS002G019082P06AtanRatio : Rat := ((-874080508012050285721 : Rat) / 7217253670523201142884)
def q11EdgeS002G019082P06AtanDown : Rat := ((-133161688095 : Rat) / 1099511627776)
def q11EdgeS002G019082P06AtanUp : Rat := ((-66580844047 : Rat) / 549755813888)
def q11EdgeS002G019082P06AtanIndex : Nat := 1
theorem q11EdgeS002G019082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082P06AtanArgument = q11EdgeS002G019082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082P06AtanArgument = N3.frac (1749593834712050285721) (218878331675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (0 : Int) * 218878331675000000000 ≤ (1749593834712050285721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1749593834712050285721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082P06AtanMagnitude = N3.frac (1749593834712050285721) (218878331675000000000) := rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1749593834712050285721 : Int) * 218878331675000000000 = (1749593834712050285721 : Int) * 218878331675000000000 := rfl
  have hBridge11 : q11EdgeS002G019082P06AtanArgument = q11EdgeS002G019082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082P06AtanMagnitude = q11EdgeS002G019082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G019082P06AtanMagnitude = N3.frac (1749593834712050285721) (218878331675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (1 : Int) * 218878331675000000000 < (1749593834712050285721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1530715503037050285720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1749593834712050285721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1749593834712050285721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218878331675000000000 * (1749593834712050285721 : Int) = (218878331675000000000 : Int) * 1 * (1749593834712050285721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082P06AtanMagnitude) = N3.frac (218878331675000000000) (1749593834712050285721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082P06AtanReduced = N3.frac (218878331675000000000) (1749593834712050285721) := rfl
  have hInt14 : (1749593834712050285721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1749593834712050285721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218878331675000000000 : Int) * 1749593834712050285721 = (218878331675000000000 : Int) * 1749593834712050285721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082P06AtanMagnitude) = q11EdgeS002G019082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082P06AtanIndex_exact : atIdx q11EdgeS002G019082P06AtanReduced = q11EdgeS002G019082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G019082P06AtanReduced = N3.frac (218878331675000000000) (1749593834712050285721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1749593834712050285721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1749593834712050285720 rfl
  have hInt12 : (1 : Int) * 1749593834712050285721 ≤ (218878331675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1432818687949714279 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G019082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1749593834712050285721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1749593834712050285720 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (218878331675000000000 : Int) * 8 < (3 : Int) * 1749593834712050285721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3497754850736150857162 rfl
  have hBridge25 : q11EdgeS002G019082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G019082P06AtanIndex]
theorem q11EdgeS002G019082P06AtanRatio_exact : (q11EdgeS002G019082P06AtanReduced - (q11EdgeS002G019082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082P06AtanReduced * ((q11EdgeS002G019082P06AtanIndex : Rat) / 4)) = q11EdgeS002G019082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G019082P06AtanReduced = N3.frac (218878331675000000000) (1749593834712050285721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G019082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G019082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G019082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1749593834712050285721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6998375338848201142884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218878331675000000000 : Int) * 4 - (1 : Int) * 1749593834712050285721) * (6998375338848201142884 : Int) = (-874080508012050285721 : Int) * 1749593834712050285721 * 4 := rfl
  have hBridge16 : (q11EdgeS002G019082P06AtanReduced - ((q11EdgeS002G019082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-874080508012050285721) (6998375338848201142884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1749593834712050285721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1749593834712050285721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218878331675000000000 : Int) * (1 : Int) * (1749593834712050285721 : Int) = (54719582918750000000 : Int) * 1749593834712050285721 * 4 := rfl
  have hBridge22 : (q11EdgeS002G019082P06AtanReduced * ((q11EdgeS002G019082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (54719582918750000000) (1749593834712050285721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1749593834712050285721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1749593834712050285721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1749593834712050285721 + (54719582918750000000 : Int) * 1) * (1749593834712050285721 : Int) = (1804313417630800285721 : Int) * 1 * 1749593834712050285721 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082P06AtanReduced * ((q11EdgeS002G019082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1804313417630800285721) (1749593834712050285721) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6998375338848201142884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1749593834712050285721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7217253670523201142884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1804313417630800285721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-874080508012050285721 : Int) * 1749593834712050285721 * (7217253670523201142884 : Int) = (-874080508012050285721 : Int) * 6998375338848201142884 * (1804313417630800285721 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P06AtanReduced - ((q11EdgeS002G019082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P06AtanReduced * ((q11EdgeS002G019082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-874080508012050285721) (7217253670523201142884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082P06AtanRatio = N3.frac (-874080508012050285721) (7217253670523201142884) := rfl
  have hInt35 : (7217253670523201142884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7217253670523201142884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-874080508012050285721 : Int) * 7217253670523201142884 = (-874080508012050285721 : Int) * 7217253670523201142884 := rfl
  have hBridge38 : ((q11EdgeS002G019082P06AtanReduced - ((q11EdgeS002G019082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P06AtanReduced * ((q11EdgeS002G019082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082P06AtanDown_exact : rdn q11EdgeS002G019082P06AtanRatio = q11EdgeS002G019082P06AtanDown := by
  have hBridge1 : q11EdgeS002G019082P06AtanRatio = N3.frac (-874080508012050285721) (7217253670523201142884) := rfl
  have hInt2 : 0 < (7217253670523201142884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-133161688095 : Int) * 7217253670523201142884 ≤ (-874080508012050285721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5101986573404136979484 rfl
  have hInt4 : (-874080508012050285721 : Int) * 1099511627776 < ((-133161688095 : Int)+1) * 7217253670523201142884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2115267097119064163399 rfl
  have hBridge5 : (rdn q11EdgeS002G019082P06AtanRatio) = N3.frac (-133161688095) 1099511627776 := root129_rdn_cert (-133161688095 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-133161688095 : Int) * 1099511627776 = (-133161688095 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082P06AtanRatio) = q11EdgeS002G019082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082P06AtanUp_exact : rup q11EdgeS002G019082P06AtanRatio = q11EdgeS002G019082P06AtanUp := by
  have hBridge1 : q11EdgeS002G019082P06AtanRatio = N3.frac (-874080508012050285721) (7217253670523201142884) := rfl
  have hInt2 : 0 < (7217253670523201142884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-133161688094 : Int)-1) * 7217253670523201142884 < (-874080508012050285721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5101986573404136979483 rfl
  have hInt4 : (-874080508012050285721 : Int) * 1099511627776 ≤ (-133161688094 : Int) * 7217253670523201142884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2115267097119064163400 rfl
  have hBridge5 : (rup q11EdgeS002G019082P06AtanRatio) = N3.frac (-133161688094) 1099511627776 := root129_rup_cert (-133161688094 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P06AtanUp = N3.frac (-66580844047) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-133161688094 : Int) * 549755813888 = (-66580844047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082P06AtanRatio) = q11EdgeS002G019082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082P06AtanH0 : Rat := ((197869572125364464477664581687374348358351261577378283387117092320209585098420603112036773754075124241610312617455831073977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G019082P06AtanH1 : Rat := ((163038558926663064889994970789928553266967725326598386412665327658314593114481788643363021652933397 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G019082P06AtanH2 : Rat := ((134637942477573954192643946322392859503245707459056344420870112306474638877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G019082P06AtanH3 : Rat := ((15895315978669320693676667639913526985853287371911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G019082P06AtanH4 : Rat := ((13138595699174130339206711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G019082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P06AtanP1 : Rat := ((17732035176310064729025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G019082P06AtanP2 : Rat := ((314425071493897508339912556502985346677450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G019082P06AtanP3 : Rat := ((5575396428043597611813504399539561380721402361624274412118441890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G019082P06AtanP4 : Rat := ((98863125583942559496934944168859351987041914366651842853435957987330190486021849312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G019082P06AtanP5 : Rat := ((1753044420494428974007872988787392187012563600553049485311763777645464603128452788216997990498055814080087890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G019082P06AtanP6 : Rat := ((31085045329841307122350586814466151751899327740746339184692950260612628552897055821808339569678848649702183758516208856454824462890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G019082P06AtanH6_exact : hsum (-q11EdgeS002G019082P06AtanDown ^ 2) 6 0 = q11EdgeS002G019082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge8 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (-17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082P06AtanH5_exact : hsum (-q11EdgeS002G019082P06AtanDown ^ 2) 5 1 = q11EdgeS002G019082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge8 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (-17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17732035176310064729025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH6)) = q11EdgeS002G019082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P06AtanDown ^ 2) 5 0 q11EdgeS002G019082P06AtanH6 q11EdgeS002G019082P06AtanH5 q11EdgeS002G019082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_38b0b94b777c066a : q11EdgeS002G019082P06AtanH4 = N3.frac (13138595699174130339206711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanH4_exact : hsum (-q11EdgeS002G019082P06AtanDown ^ 2) 4 2 = q11EdgeS002G019082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge8 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (-17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P06AtanH4 = N3.frac (13138595699174130339206711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38b0b94b777c066a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17732035176310064729025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17732035176310064729025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH5) = N3.frac (-17732035176310064729025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17732035176310064729025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13138595699174130339206711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH5)) = N3.frac (13138595699174130339206711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13138595699174130339206711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13138595699174130339206711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH5)) = q11EdgeS002G019082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P06AtanDown ^ 2) 4 1 q11EdgeS002G019082P06AtanH5 q11EdgeS002G019082P06AtanH4 q11EdgeS002G019082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e081c79953b4b0a2 : q11EdgeS002G019082P06AtanH3 = N3.frac (15895315978669320693676667639913526985853287371911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanH3_exact : hsum (-q11EdgeS002G019082P06AtanDown ^ 2) 3 3 = q11EdgeS002G019082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge8 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (-17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P06AtanH3 = N3.frac (15895315978669320693676667639913526985853287371911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e081c79953b4b0a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P06AtanH4 = N3.frac (13138595699174130339206711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38b0b94b777c066a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17732035176310064729025 : Int) * (13138595699174130339206711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-25886004567230200937695074280798032908852942975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH4) = N3.frac (-25886004567230200937695074280798032908852942975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-25886004567230200937695074280798032908852942975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15895315978669320693676667639913526985853287371911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH4)) = N3.frac (15895315978669320693676667639913526985853287371911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15895315978669320693676667639913526985853287371911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15895315978669320693676667639913526985853287371911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH4)) = q11EdgeS002G019082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P06AtanDown ^ 2) 3 2 q11EdgeS002G019082P06AtanH4 q11EdgeS002G019082P06AtanH3 q11EdgeS002G019082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c3751f93f7cd0d2e : q11EdgeS002G019082P06AtanH2 = N3.frac (134637942477573954192643946322392859503245707459056344420870112306474638877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanH2_exact : hsum (-q11EdgeS002G019082P06AtanDown ^ 2) 2 4 = q11EdgeS002G019082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge8 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (-17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P06AtanH2 = N3.frac (134637942477573954192643946322392859503245707459056344420870112306474638877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3751f93f7cd0d2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P06AtanH3 = N3.frac (15895315978669320693676667639913526985853287371911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e081c79953b4b0a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17732035176310064729025 : Int) * (15895315978669320693676667639913526985853287371911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-281856302072327837053992246962373243094110520073263070898713038611416775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH3) = N3.frac (-281856302072327837053992246962373243094110520073263070898713038611416775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-281856302072327837053992246962373243094110520073263070898713038611416775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134637942477573954192643946322392859503245707459056344420870112306474638877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH3)) = N3.frac (134637942477573954192643946322392859503245707459056344420870112306474638877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134637942477573954192643946322392859503245707459056344420870112306474638877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134637942477573954192643946322392859503245707459056344420870112306474638877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH3)) = q11EdgeS002G019082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P06AtanDown ^ 2) 2 3 q11EdgeS002G019082P06AtanH3 q11EdgeS002G019082P06AtanH2 q11EdgeS002G019082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4d0885ae06cb9020 : q11EdgeS002G019082P06AtanH1 = N3.frac (163038558926663064889994970789928553266967725326598386412665327658314593114481788643363021652933397) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanH1_exact : hsum (-q11EdgeS002G019082P06AtanDown ^ 2) 1 5 = q11EdgeS002G019082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge8 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (-17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P06AtanH1 = N3.frac (163038558926663064889994970789928553266967725326598386412665327658314593114481788643363021652933397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d0885ae06cb9020
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P06AtanH2 = N3.frac (134637942477573954192643946322392859503245707459056344420870112306474638877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3751f93f7cd0d2e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17732035176310064729025 : Int) * (134637942477573954192643946322392859503245707459056344420870112306474638877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-477480946415670484807233528375653185813507631621292291085625381332108590209177902801686347060985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH2) = N3.frac (-477480946415670484807233528375653185813507631621292291085625381332108590209177902801686347060985) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-477480946415670484807233528375653185813507631621292291085625381332108590209177902801686347060985 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163038558926663064889994970789928553266967725326598386412665327658314593114481788643363021652933397 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH2)) = N3.frac (163038558926663064889994970789928553266967725326598386412665327658314593114481788643363021652933397) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163038558926663064889994970789928553266967725326598386412665327658314593114481788643363021652933397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163038558926663064889994970789928553266967725326598386412665327658314593114481788643363021652933397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH2)) = q11EdgeS002G019082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P06AtanDown ^ 2) 1 4 q11EdgeS002G019082P06AtanH2 q11EdgeS002G019082P06AtanH1 q11EdgeS002G019082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f5ebb649d0f93fde : q11EdgeS002G019082P06AtanH0 = N3.frac (197869572125364464477664581687374348358351261577378283387117092320209585098420603112036773754075124241610312617455831073977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanH0_exact : hsum (-q11EdgeS002G019082P06AtanDown ^ 2) 0 6 = q11EdgeS002G019082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge8 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (-17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P06AtanH0 = N3.frac (197869572125364464477664581687374348358351261577378283387117092320209585098420603112036773754075124241610312617455831073977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f5ebb649d0f93fde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P06AtanH1 = N3.frac (163038558926663064889994970789928553266967725326598386412665327658314593114481788643363021652933397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d0885ae06cb9020
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17732035176310064729025 : Int) * (163038558926663064889994970789928553266967725326598386412665327658314593114481788643363021652933397 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-963668487327496925841194556857565965036084470471927100843678133420281796876168874445918448495488778954231624445725915975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH1) = N3.frac (-963668487327496925841194556857565965036084470471927100843678133420281796876168874445918448495488778954231624445725915975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-963668487327496925841194556857565965036084470471927100843678133420281796876168874445918448495488778954231624445725915975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (197869572125364464477664581687374348358351261577378283387117092320209585098420603112036773754075124241610312617455831073977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH1)) = N3.frac (197869572125364464477664581687374348358351261577378283387117092320209585098420603112036773754075124241610312617455831073977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (197869572125364464477664581687374348358351261577378283387117092320209585098420603112036773754075124241610312617455831073977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (197869572125364464477664581687374348358351261577378283387117092320209585098420603112036773754075124241610312617455831073977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P06AtanDown ^ 2)) * q11EdgeS002G019082P06AtanH1)) = q11EdgeS002G019082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P06AtanDown ^ 2) 0 5 q11EdgeS002G019082P06AtanH1 q11EdgeS002G019082P06AtanH0 q11EdgeS002G019082P06AtanH1_exact hBridge33
theorem q11EdgeS002G019082P06AtanP0_exact : (q11EdgeS002G019082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G019082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cc52886f9cb3e6a0 : q11EdgeS002G019082P06AtanP1 = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanP1_exact : (q11EdgeS002G019082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G019082P06AtanP1 = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc52886f9cb3e6a0
  have hBridge2 : q11EdgeS002G019082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge10 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17732035176310064729025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P06AtanP0 * (q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17732035176310064729025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17732035176310064729025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P06AtanP0 * (q11EdgeS002G019082P06AtanDown ^ 2)) = q11EdgeS002G019082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P06AtanDown ^ 2) 0 q11EdgeS002G019082P06AtanP0 q11EdgeS002G019082P06AtanP1 q11EdgeS002G019082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_08b4ef6f782dff52 : q11EdgeS002G019082P06AtanP2 = N3.frac (314425071493897508339912556502985346677450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanP2_exact : (q11EdgeS002G019082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G019082P06AtanP2 = N3.frac (314425071493897508339912556502985346677450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08b4ef6f782dff52
  have hBridge2 : q11EdgeS002G019082P06AtanP1 = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc52886f9cb3e6a0
  have hBridge3 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge10 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17732035176310064729025 : Int) * (17732035176310064729025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (314425071493897508339912556502985346677450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P06AtanP1 * (q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (314425071493897508339912556502985346677450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314425071493897508339912556502985346677450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (314425071493897508339912556502985346677450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P06AtanP1 * (q11EdgeS002G019082P06AtanDown ^ 2)) = q11EdgeS002G019082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P06AtanDown ^ 2) 1 q11EdgeS002G019082P06AtanP1 q11EdgeS002G019082P06AtanP2 q11EdgeS002G019082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9ded9faa5ec6a2c1 : q11EdgeS002G019082P06AtanP3 = N3.frac (5575396428043597611813504399539561380721402361624274412118441890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanP3_exact : (q11EdgeS002G019082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G019082P06AtanP3 = N3.frac (5575396428043597611813504399539561380721402361624274412118441890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ded9faa5ec6a2c1
  have hBridge2 : q11EdgeS002G019082P06AtanP2 = N3.frac (314425071493897508339912556502985346677450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08b4ef6f782dff52
  have hBridge3 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge10 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (314425071493897508339912556502985346677450625 : Int) * (17732035176310064729025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5575396428043597611813504399539561380721402361624274412118441890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P06AtanP2 * (q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (5575396428043597611813504399539561380721402361624274412118441890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5575396428043597611813504399539561380721402361624274412118441890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5575396428043597611813504399539561380721402361624274412118441890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P06AtanP2 * (q11EdgeS002G019082P06AtanDown ^ 2)) = q11EdgeS002G019082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P06AtanDown ^ 2) 2 q11EdgeS002G019082P06AtanP2 q11EdgeS002G019082P06AtanP3 q11EdgeS002G019082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_91af9650e3e6a463 : q11EdgeS002G019082P06AtanP4 = N3.frac (98863125583942559496934944168859351987041914366651842853435957987330190486021849312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanP4_exact : (q11EdgeS002G019082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G019082P06AtanP4 = N3.frac (98863125583942559496934944168859351987041914366651842853435957987330190486021849312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_91af9650e3e6a463
  have hBridge2 : q11EdgeS002G019082P06AtanP3 = N3.frac (5575396428043597611813504399539561380721402361624274412118441890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ded9faa5ec6a2c1
  have hBridge3 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge10 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5575396428043597611813504399539561380721402361624274412118441890625 : Int) * (17732035176310064729025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (98863125583942559496934944168859351987041914366651842853435957987330190486021849312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P06AtanP3 * (q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (98863125583942559496934944168859351987041914366651842853435957987330190486021849312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98863125583942559496934944168859351987041914366651842853435957987330190486021849312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (98863125583942559496934944168859351987041914366651842853435957987330190486021849312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P06AtanP3 * (q11EdgeS002G019082P06AtanDown ^ 2)) = q11EdgeS002G019082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P06AtanDown ^ 2) 3 q11EdgeS002G019082P06AtanP3 q11EdgeS002G019082P06AtanP4 q11EdgeS002G019082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1a23113bcdb9d3b : q11EdgeS002G019082P06AtanP5 = N3.frac (1753044420494428974007872988787392187012563600553049485311763777645464603128452788216997990498055814080087890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanP5_exact : (q11EdgeS002G019082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G019082P06AtanP5 = N3.frac (1753044420494428974007872988787392187012563600553049485311763777645464603128452788216997990498055814080087890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1a23113bcdb9d3b
  have hBridge2 : q11EdgeS002G019082P06AtanP4 = N3.frac (98863125583942559496934944168859351987041914366651842853435957987330190486021849312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_91af9650e3e6a463
  have hBridge3 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge10 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98863125583942559496934944168859351987041914366651842853435957987330190486021849312890625 : Int) * (17732035176310064729025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1753044420494428974007872988787392187012563600553049485311763777645464603128452788216997990498055814080087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P06AtanP4 * (q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (1753044420494428974007872988787392187012563600553049485311763777645464603128452788216997990498055814080087890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1753044420494428974007872988787392187012563600553049485311763777645464603128452788216997990498055814080087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1753044420494428974007872988787392187012563600553049485311763777645464603128452788216997990498055814080087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P06AtanP4 * (q11EdgeS002G019082P06AtanDown ^ 2)) = q11EdgeS002G019082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P06AtanDown ^ 2) 4 q11EdgeS002G019082P06AtanP4 q11EdgeS002G019082P06AtanP5 q11EdgeS002G019082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6099ea48b6e240b9 : q11EdgeS002G019082P06AtanP6 = N3.frac (31085045329841307122350586814466151751899327740746339184692950260612628552897055821808339569678848649702183758516208856454824462890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanP6_exact : (q11EdgeS002G019082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G019082P06AtanP6 = N3.frac (31085045329841307122350586814466151751899327740746339184692950260612628552897055821808339569678848649702183758516208856454824462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6099ea48b6e240b9
  have hBridge2 : q11EdgeS002G019082P06AtanP5 = N3.frac (1753044420494428974007872988787392187012563600553049485311763777645464603128452788216997990498055814080087890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1a23113bcdb9d3b
  have hBridge3 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-133161688095 : Int) * (-133161688095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17732035176310064729025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P06AtanDown ^ 2) = (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanDown) := pow_two q11EdgeS002G019082P06AtanDown
  have hBridge10 : (q11EdgeS002G019082P06AtanDown ^ 2) = N3.frac (17732035176310064729025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1753044420494428974007872988787392187012563600553049485311763777645464603128452788216997990498055814080087890625 : Int) * (17732035176310064729025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (31085045329841307122350586814466151751899327740746339184692950260612628552897055821808339569678848649702183758516208856454824462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P06AtanP5 * (q11EdgeS002G019082P06AtanDown ^ 2)) = N3.frac (31085045329841307122350586814466151751899327740746339184692950260612628552897055821808339569678848649702183758516208856454824462890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31085045329841307122350586814466151751899327740746339184692950260612628552897055821808339569678848649702183758516208856454824462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (31085045329841307122350586814466151751899327740746339184692950260612628552897055821808339569678848649702183758516208856454824462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P06AtanP5 * (q11EdgeS002G019082P06AtanDown ^ 2)) = q11EdgeS002G019082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P06AtanDown ^ 2) 5 q11EdgeS002G019082P06AtanP5 q11EdgeS002G019082P06AtanP6 q11EdgeS002G019082P06AtanP5_exact hBridge19
def q11EdgeS002G019082P06AtanSeries : QI := ⟨((-414096263876519037864464858523060721968236066509636289818125610084292692550525190771735190203845673083733821413616473452754534980287001031192971599032290320595 : Rat) / (1001 * 2 ^ 520)), ((-414096263872756709650561335561077216311140370192219654237232143425964801910834040298901843598883179988619563060551092162025052779391910057299849759954854010669 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G019082P06AtanShifted : QI := ⟨((203899897245311514916087963606069124210224797559439934763671481968195336478532131235230318918300726243227918469699621323111951147393320994233529526806353707132389722444114961 : Rat) / (477313995361328125 * 2 ^ 520)), ((203899897247105532813109822498402272204167334398589939241830514500778258152542888870098022991035342905867984880416392115244212332370834933513219768174243431092496859322799087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G019082P06AtanPositive : QI := ⟨((2369585989248505237183886691708864223010214089371624122745700855129512536756868405864191526753396585037096106897122840597003478274266064556164977118338528140405827555360091153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2369585989250299255089100210597457466033864633427085194102282034382318228066561100147719805651633899773331556713885186542405833386272797573145233544212496060481889332531188719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G019082P06AtanValue : QI := ⟨((1590268241957 : Rat) / 1099511627776), ((198783530245 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_de1f6222077e7934 : q11EdgeS002G019082P06AtanSeries.lo = N3.frac (-414096263876519037864464858523060721968236066509636289818125610084292692550525190771735190203845673083733821413616473452754534980287001031192971599032290320595) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dbbab4e9c57c7a42 : q11EdgeS002G019082P06AtanSeries.hi = N3.frac (-414096263872756709650561335561077216311140370192219654237232143425964801910834040298901843598883179988619563060551092162025052779391910057299849759954854010669) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanSeries_exact : atser q11EdgeS002G019082P06AtanRatio = q11EdgeS002G019082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082P06AtanRatio q11EdgeS002G019082P06AtanDown q11EdgeS002G019082P06AtanUp q11EdgeS002G019082P06AtanH0 q11EdgeS002G019082P06AtanP6 q11EdgeS002G019082P06AtanSeries
    q11EdgeS002G019082P06AtanDown_exact q11EdgeS002G019082P06AtanUp_exact q11EdgeS002G019082P06AtanH0_exact q11EdgeS002G019082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P06AtanDown = N3.frac (-133161688095) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082P06AtanUp = N3.frac (-66580844047) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082P06AtanH0 = N3.frac (197869572125364464477664581687374348358351261577378283387117092320209585098420603112036773754075124241610312617455831073977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f5ebb649d0f93fde
  have hBridge7 : q11EdgeS002G019082P06AtanP6 = N3.frac (31085045329841307122350586814466151751899327740746339184692950260612628552897055821808339569678848649702183758516208856454824462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6099ea48b6e240b9
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-133161688095 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133161688094 rfl
  have hBridge11 : q11EdgeS002G019082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-133161688095 : Int) * (197869572125364464477664581687374348358351261577378283387117092320209585098420603112036773754075124241610312617455831073977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-26348646246848889056971478120682791775598645982616604680221806388787068635905244228726827206810233929459685869301096429911934145203815 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanH0) = N3.frac (-26348646246848889056971478120682791775598645982616604680221806388787068635905244228726827206810233929459685869301096429911934145203815) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G019082P06AtanDown) = N3.frac (133161688095) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-133161688095) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (133161688095 : Int) * (31085045329841307122350586814466151751899327740746339184692950260612628552897055821808339569678848649702183758516208856454824462890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4139337110631264534873550844628161333521356104453445041025159240949047806978968955987446012647421363210354108291910203745113962585417308349609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G019082P06AtanDown) * q11EdgeS002G019082P06AtanP6) = N3.frac (4139337110631264534873550844628161333521356104453445041025159240949047806978968955987446012647421363210354108291910203745113962585417308349609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4139337110631264534873550844628161333521356104453445041025159240949047806978968955987446012647421363210354108291910203745113962585417308349609375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4139337110631264534873550844628161333521356104453445041025159240949047806978968955987446012647421363210354108291910203745113962585417308349609375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G019082P06AtanDown) * q11EdgeS002G019082P06AtanP6) / (13 : Rat)) = N3.frac (4139337110631264534873550844628161333521356104453445041025159240949047806978968955987446012647421363210354108291910203745113962585417308349609375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-26348646246848889056971478120682791775598645982616604680221806388787068635905244228726827206810233929459685869301096429911934145203815 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4139337110631264534873550844628161333521356104453445041025159240949047806978968955987446012647421363210354108291910203745113962585417308349609375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-414096263876519037864464858523060721968236066509636289818125610084292692550525190771735190203845673083733821413616473452754534980287001031192971599032290320595 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanH0) - (((-q11EdgeS002G019082P06AtanDown) * q11EdgeS002G019082P06AtanP6) / (13 : Rat))) = N3.frac (-414096263876519037864464858523060721968236066509636289818125610084292692550525190771735190203845673083733821413616473452754534980287001031192971599032290320595) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-26348646246848889056971478120682791775598645982616604680221806388787068635905244228726827206810233929459685869301096429911934145203815 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4139337110631264534873550844628161333521356104453445041025159240949047806978968955987446012647421363210354108291910203745113962585417308349609375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-414096263875881579949427643784690195138163329664274000978039779547974818027419037409460428984623606397786118523682078920077580808910253480954817333546450476845 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanH0) + (((-q11EdgeS002G019082P06AtanDown) * q11EdgeS002G019082P06AtanP6) / (13 : Rat))) = N3.frac (-414096263875881579949427643784690195138163329664274000978039779547974818027419037409460428984623606397786118523682078920077580808910253480954817333546450476845) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-66580844047 : Int) * 1099511627776 - (-133161688095 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G019082P06AtanUp - q11EdgeS002G019082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-414096263875881579949427643784690195138163329664274000978039779547974818027419037409460428984623606397786118523682078920077580808910253480954817333546450476845 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-414096263872756709650561335561077216311140370192219654237232143425964801910834040298901843598883179988619563060551092162025052779391910057299849759954854010669 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanH0) + (((-q11EdgeS002G019082P06AtanDown) * q11EdgeS002G019082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P06AtanUp - q11EdgeS002G019082P06AtanDown)) = N3.frac (-414096263872756709650561335561077216311140370192219654237232143425964801910834040298901843598883179988619563060551092162025052779391910057299849759954854010669) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G019082P06AtanSeries.lo = N3.frac (-414096263876519037864464858523060721968236066509636289818125610084292692550525190771735190203845673083733821413616473452754534980287001031192971599032290320595) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de1f6222077e7934
  have hBridge53 : q11EdgeS002G019082P06AtanSeries.hi = N3.frac (-414096263872756709650561335561077216311140370192219654237232143425964801910834040298901843598883179988619563060551092162025052779391910057299849759954854010669) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbbab4e9c57c7a42
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-414096263876519037864464858523060721968236066509636289818125610084292692550525190771735190203845673083733821413616473452754534980287001031192971599032290320595 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-414096263876519037864464858523060721968236066509636289818125610084292692550525190771735190203845673083733821413616473452754534980287001031192971599032290320595 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanH0) - (((-q11EdgeS002G019082P06AtanDown) * q11EdgeS002G019082P06AtanP6) / (13 : Rat))) = q11EdgeS002G019082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-414096263872756709650561335561077216311140370192219654237232143425964801910834040298901843598883179988619563060551092162025052779391910057299849759954854010669 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-414096263872756709650561335561077216311140370192219654237232143425964801910834040298901843598883179988619563060551092162025052779391910057299849759954854010669 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G019082P06AtanDown * q11EdgeS002G019082P06AtanH0) + (((-q11EdgeS002G019082P06AtanDown) * q11EdgeS002G019082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P06AtanUp - q11EdgeS002G019082P06AtanDown)) = q11EdgeS002G019082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4bb0d32adeacb266 : q11EdgeS002G019082P06AtanShifted.lo = N3.frac (203899897245311514916087963606069124210224797559439934763671481968195336478532131235230318918300726243227918469699621323111951147393320994233529526806353707132389722444114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95e6cf57708b2f4f : q11EdgeS002G019082P06AtanShifted.hi = N3.frac (203899897247105532813109822498402272204167334398589939241830514500778258152542888870098022991035342905867984880416392115244212332370834933513219768174243431092496859322799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanShifted_exact : atanS q11EdgeS002G019082P06AtanReduced = q11EdgeS002G019082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082P06AtanReduced q11EdgeS002G019082P06AtanRatio q11EdgeS002G019082P06AtanIndex q11EdgeS002G019082P06AtanSeries q11EdgeS002G019082P06AtanShifted
    q11EdgeS002G019082P06AtanIndex_exact q11EdgeS002G019082P06AtanRatio_exact q11EdgeS002G019082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G019082P06AtanSeries.lo = N3.frac (-414096263876519037864464858523060721968236066509636289818125610084292692550525190771735190203845673083733821413616473452754534980287001031192971599032290320595) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de1f6222077e7934
  have hBridge9 : q11EdgeS002G019082P06AtanSeries.hi = N3.frac (-414096263872756709650561335561077216311140370192219654237232143425964801910834040298901843598883179988619563060551092162025052779391910057299849759954854010669) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbbab4e9c57c7a42
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-414096263876519037864464858523060721968236066509636289818125610084292692550525190771735190203845673083733821413616473452754534980287001031192971599032290320595 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (203899897245311514916087963606069124210224797559439934763671481968195336478532131235230318918300726243227918469699621323111951147393320994233529526806353707132389722444114961 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G019082P06AtanSeries.lo) = N3.frac (203899897245311514916087963606069124210224797559439934763671481968195336478532131235230318918300726243227918469699621323111951147393320994233529526806353707132389722444114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-414096263872756709650561335561077216311140370192219654237232143425964801910834040298901843598883179988619563060551092162025052779391910057299849759954854010669 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (203899897247105532813109822498402272204167334398589939241830514500778258152542888870098022991035342905867984880416392115244212332370834933513219768174243431092496859322799087 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G019082P06AtanSeries.hi) = N3.frac (203899897247105532813109822498402272204167334398589939241830514500778258152542888870098022991035342905867984880416392115244212332370834933513219768174243431092496859322799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G019082P06AtanShifted.lo = N3.frac (203899897245311514916087963606069124210224797559439934763671481968195336478532131235230318918300726243227918469699621323111951147393320994233529526806353707132389722444114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bb0d32adeacb266
  have hBridge21 : q11EdgeS002G019082P06AtanShifted.hi = N3.frac (203899897247105532813109822498402272204167334398589939241830514500778258152542888870098022991035342905867984880416392115244212332370834933513219768174243431092496859322799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95e6cf57708b2f4f
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (203899897245311514916087963606069124210224797559439934763671481968195336478532131235230318918300726243227918469699621323111951147393320994233529526806353707132389722444114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (203899897245311514916087963606069124210224797559439934763671481968195336478532131235230318918300726243227918469699621323111951147393320994233529526806353707132389722444114961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G019082P06AtanSeries.lo) = q11EdgeS002G019082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (203899897247105532813109822498402272204167334398589939241830514500778258152542888870098022991035342905867984880416392115244212332370834933513219768174243431092496859322799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (203899897247105532813109822498402272204167334398589939241830514500778258152542888870098022991035342905867984880416392115244212332370834933513219768174243431092496859322799087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G019082P06AtanSeries.hi) = q11EdgeS002G019082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G019082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4140a1fb7f3ba219 : q11EdgeS002G019082P06AtanPositive.lo = N3.frac (2369585989248505237183886691708864223010214089371624122745700855129512536756868405864191526753396585037096106897122840597003478274266064556164977118338528140405827555360091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ab5282122fe45f9 : q11EdgeS002G019082P06AtanPositive.hi = N3.frac (2369585989250299255089100210597457466033864633427085194102282034382318228066561100147719805651633899773331556713885186542405833386272797573145233544212496060481889332531188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P06AtanPositive_exact : atanP q11EdgeS002G019082P06AtanMagnitude = q11EdgeS002G019082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082P06AtanMagnitude q11EdgeS002G019082P06AtanReduced q11EdgeS002G019082P06AtanShifted q11EdgeS002G019082P06AtanPositive
    q11EdgeS002G019082P06AtanReduced_exact q11EdgeS002G019082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P06AtanMagnitude = N3.frac (1749593834712050285721) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (1 : Int) * 218878331675000000000 < (1749593834712050285721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1530715503037050285720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082P06AtanShifted.lo = N3.frac (203899897245311514916087963606069124210224797559439934763671481968195336478532131235230318918300726243227918469699621323111951147393320994233529526806353707132389722444114961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bb0d32adeacb266
  have hBridge24 : q11EdgeS002G019082P06AtanShifted.hi = N3.frac (203899897247105532813109822498402272204167334398589939241830514500778258152542888870098022991035342905867984880416392115244212332370834933513219768174243431092496859322799087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95e6cf57708b2f4f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (203899897247105532813109822498402272204167334398589939241830514500778258152542888870098022991035342905867984880416392115244212332370834933513219768174243431092496859322799087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2369585989248505237183886691708864223010214089371624122745700855129512536756868405864191526753396585037096106897122840597003478274266064556164977118338528140405827555360091153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P06AtanShifted.hi) = N3.frac (2369585989248505237183886691708864223010214089371624122745700855129512536756868405864191526753396585037096106897122840597003478274266064556164977118338528140405827555360091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (203899897245311514916087963606069124210224797559439934763671481968195336478532131235230318918300726243227918469699621323111951147393320994233529526806353707132389722444114961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2369585989250299255089100210597457466033864633427085194102282034382318228066561100147719805651633899773331556713885186542405833386272797573145233544212496060481889332531188719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P06AtanShifted.lo) = N3.frac (2369585989250299255089100210597457466033864633427085194102282034382318228066561100147719805651633899773331556713885186542405833386272797573145233544212496060481889332531188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082P06AtanPositive.lo = N3.frac (2369585989248505237183886691708864223010214089371624122745700855129512536756868405864191526753396585037096106897122840597003478274266064556164977118338528140405827555360091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4140a1fb7f3ba219
  have hBridge46 : q11EdgeS002G019082P06AtanPositive.hi = N3.frac (2369585989250299255089100210597457466033864633427085194102282034382318228066561100147719805651633899773331556713885186542405833386272797573145233544212496060481889332531188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ab5282122fe45f9
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2369585989248505237183886691708864223010214089371624122745700855129512536756868405864191526753396585037096106897122840597003478274266064556164977118338528140405827555360091153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2369585989248505237183886691708864223010214089371624122745700855129512536756868405864191526753396585037096106897122840597003478274266064556164977118338528140405827555360091153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P06AtanShifted.hi) = q11EdgeS002G019082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2369585989250299255089100210597457466033864633427085194102282034382318228066561100147719805651633899773331556713885186542405833386272797573145233544212496060481889332531188719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2369585989250299255089100210597457466033864633427085194102282034382318228066561100147719805651633899773331556713885186542405833386272797573145233544212496060481889332531188719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P06AtanShifted.lo) = q11EdgeS002G019082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082P06AtanValue_exact : atanI q11EdgeS002G019082P06AtanArgument = q11EdgeS002G019082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082P06AtanArgument q11EdgeS002G019082P06AtanMagnitude q11EdgeS002G019082P06AtanPositive q11EdgeS002G019082P06AtanValue
    q11EdgeS002G019082P06AtanMagnitude_exact q11EdgeS002G019082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P06AtanArgument = N3.frac (1749593834712050285721) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (0 : Int) * 218878331675000000000 ≤ (1749593834712050285721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1749593834712050285721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P06AtanPositive.lo = N3.frac (2369585989248505237183886691708864223010214089371624122745700855129512536756868405864191526753396585037096106897122840597003478274266064556164977118338528140405827555360091153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4140a1fb7f3ba219
  have hBridge10 : q11EdgeS002G019082P06AtanPositive.hi = N3.frac (2369585989250299255089100210597457466033864633427085194102282034382318228066561100147719805651633899773331556713885186542405833386272797573145233544212496060481889332531188719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ab5282122fe45f9
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1590268241957 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2369585989248505237183886691708864223010214089371624122745700855129512536756868405864191526753396585037096106897122840597003478274266064556164977118338528140405827555360091153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1421924749414954053382837011842143506728498597490619512105347273097870028623255314160234869066528054404341742743396365671278948248642660071661329593853316630328577462766665728 rfl
  have hInt13 : (2369585989248505237183886691708864223010214089371624122745700855129512536756868405864191526753396585037096106897122840597003478274266064556164977118338528140405827555360091153 : Int) * 1099511627776 < ((1590268241957 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 216407249837064952558764431420069868955930746553934415031040056634244936477284300558841812142586976249677042662447449868834288652572979151529598464629371369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS002G019082P06AtanPositive.lo) = N3.frac (1590268241957) 1099511627776 := root129_rdn_cert (1590268241957 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1590268241960 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2369585989250299255089100210597457466033864633427085194102282034382318228066561100147719805651633899773331556713885186542405833386272797573145233544212496060481889332531188719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117804298131521871537713161006482515567642898876972588370597680590831716439484080650703289429769511520232092505485827057570295818016572491849824703723694979257458715938258943 rfl
  have hInt17 : (2369585989250299255089100210597457466033864633427085194102282034382318228066561100147719805651633899773331556713885186542405833386272797573145233544212496060481889332531188719 : Int) * 1099511627776 ≤ (1590268241960 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1520527701120497134403888282255730860116786445167581338765789649141283248661055534068373391779345519133786692900357988482542941083199066731341103354758993020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS002G019082P06AtanPositive.hi) = N3.frac (1590268241960) 1099511627776 := root129_rup_cert (1590268241960 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082P06AtanValue.lo = N3.frac (1590268241957) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G019082P06AtanValue.hi = N3.frac (198783530245) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1590268241957 : Int) * 1099511627776 = (1590268241957 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082P06AtanPositive.lo) = q11EdgeS002G019082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1590268241960 : Int) * 137438953472 = (198783530245 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082P06AtanPositive.hi) = q11EdgeS002G019082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082P06 : EV := ⟨⟨((-183939850783 : Rat) / 274877906944), ((-367879701565 : Rat) / 549755813888)⟩, ⟨((743654883433 : Rat) / 2199023255552), ((743654883435 : Rat) / 2199023255552)⟩, ⟨((1590268241957 : Rat) / 1099511627776), ((198783530245 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G019082P06AtU_exact : edge q11EdgeS002G019082P06U q11EdgeS002G019082Y = q11EdgeS002G019082P06 := by
  refine q11Edge082_exact q11EdgeS002G019082P06U q11EdgeS002G019082Y q11EdgeS002G019082P06LogArgument q11EdgeS002G019082P06AtanArgument q11EdgeS002G019082P06LogValue q11EdgeS002G019082P06AtanValue q11EdgeS002G019082P06
    q11EdgeS002G019082P06LogArgument_exact q11EdgeS002G019082P06AtanArgument_exact q11EdgeS002G019082P06LogValue_exact q11EdgeS002G019082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P06U = N3.frac (1749593834712050285721) (1257308437913362645000) := rfl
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
  have hInt18 : (0 : Int) * 1257308437913362645000 ≤ (1749593834712050285721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1749593834712050285721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082P06LogValue.lo = N3.frac (743654883433) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G019082P06LogValue.hi = N3.frac (743654883435) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (743654883433 : Int) * (2199023255552 : Int) = (743654883433 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.lo) = N3.frac (743654883433) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (743654883435 : Int) * (2199023255552 : Int) = (743654883435 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.hi) = N3.frac (743654883435) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082P06AtanValue.lo = N3.frac (1590268241957) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G019082P06AtanValue.hi = N3.frac (198783530245) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((743654883433 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1455368372119 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1455368372119) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1749593834712050285721 : Int) * (-1455368372119 : Int) * (2764850494373242389331485655040000 : Int) = (-2546303531094315379442640600212799 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2546303531094315379442640600212799) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (81510922593550777987366912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (1590268241957 : Int) * (81510922593550777987366912 : Int) = (20523305407740766337734375 : Int) * 251461687582672529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082P06AtanValue.lo) = N3.frac (20523305407740766337734375) (81510922593550777987366912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (81510922593550777987366912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2546303531094315379442640600212799 : Int) * 81510922593550777987366912 + (20523305407740766337734375 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (-1850153011663748585266690600212799 : Int) * 2764850494373242389331485655040000 * 81510922593550777987366912 := rfl
  have hBridge57 : ((q11EdgeS002G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P06AtanValue.lo)) = N3.frac (-1850153011663748585266690600212799) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((743654883435 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1455368372117 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1455368372117) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1749593834712050285721 : Int) * (-1455368372117 : Int) * (2764850494373242389331485655040000 : Int) = (-2546303531090816191773216499641357 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2546303531090816191773216499641357) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540009862182273904166305792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (198783530245 : Int) * (540009862182273904166305792 : Int) = (135966898326539075032421875 : Int) * 251461687582672529 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082P06AtanValue.hi) = N3.frac (135966898326539075032421875) (540009862182273904166305792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540009862182273904166305792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2546303531090816191773216499641357 : Int) * 540009862182273904166305792 + (135966898326539075032421875 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (-1850153011658936127607216499641357 : Int) * 2764850494373242389331485655040000 * 540009862182273904166305792 := rfl
  have hBridge77 : ((q11EdgeS002G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P06AtanValue.hi)) = N3.frac (-1850153011658936127607216499641357) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-735759403132 : Int) * 2764850494373242389331485655040000 ≤ (-1850153011663748585266690600212799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195023849499337134517367106174976 rfl
  have hInt80 : (-1850153011663748585266690600212799 : Int) * 1099511627776 < ((-735759403132 : Int)+1) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2569826644873905254814118548865023 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P06AtanValue.lo))) = N3.frac (-735759403132) 1099511627776 := root129_rdn_cert (-735759403132 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-735759403130 : Int)-1) * 2764850494373242389331485655040000 < (-1850153011658936127607216499641357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2721526509897542172605606650707967 rfl
  have hInt84 : (-1850153011658936127607216499641357 : Int) * 1099511627776 ≤ (-735759403130 : Int) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43323984475700216725879004332032 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P06AtanValue.hi))) = N3.frac (-735759403130) 1099511627776 := root129_rup_cert (-735759403130 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082P06.g.lo = N3.frac (-183939850783) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-735759403132 : Int) * 274877906944 = (-183939850783 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P06AtanValue.lo))) = q11EdgeS002G019082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082P06.g.hi = N3.frac (-367879701565) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-735759403130 : Int) * 549755813888 = (-367879701565 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P06AtanValue.hi))) = q11EdgeS002G019082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082P06.l.lo = N3.frac (743654883433) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (743654883433 : Int) * 2199023255552 = (743654883433 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.lo) = q11EdgeS002G019082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082P06.l.hi = N3.frac (743654883435) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (743654883435 : Int) * 2199023255552 = (743654883435 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P06LogValue.hi) = q11EdgeS002G019082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082P06.a.lo = N3.frac (1590268241957) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1590268241957 : Int) * 1099511627776 = (1590268241957 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G019082P06AtanValue.lo = q11EdgeS002G019082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082P06.a.hi = N3.frac (198783530245) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (198783530245 : Int) * 137438953472 = (198783530245 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G019082P06AtanValue.hi = q11EdgeS002G019082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082P06_exact : edge (q11EdgeS002G019082X - pinnedEdge 6) q11EdgeS002G019082Y = q11EdgeS002G019082P06 := by
  rw [q11EdgeS002G019082P06U_exact]
  exact q11EdgeS002G019082P06AtU_exact

end Li2Lean.P0.Q11Data
end
