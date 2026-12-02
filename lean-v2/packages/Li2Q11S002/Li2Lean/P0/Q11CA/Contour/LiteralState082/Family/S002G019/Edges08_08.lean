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
def q11EdgeS002G019082P08U : Rat := ((1435266725233709624471 : Rat) / 1257308437913362645000)
def q11EdgeS002G019082P08LogArgument : Rat := ((2107898296639928227991189243520375842029841 : Rat) / 1580824508048140089032503051281396025000000)
def q11EdgeS002G019082P08AtanArgument : Rat := ((1435266725233709624471 : Rat) / 218878331675000000000)
theorem q11EdgeS002G019082P08U_exact : q11EdgeS002G019082X - pinnedEdge 8 = q11EdgeS002G019082P08U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 32 - (40 : Int) * 1257308437913362645000) * (1257308437913362645000 : Int) = (1435266725233709624471 : Int) * 1257308437913362645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G019082X - pinnedEdge 8) = N3.frac (1435266725233709624471) (1257308437913362645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082P08U = N3.frac (1435266725233709624471) (1257308437913362645000) := rfl
  have hInt9 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1435266725233709624471 : Int) * 1257308437913362645000 = (1435266725233709624471 : Int) * 1257308437913362645000 := rfl
  have hBridge12 : (q11EdgeS002G019082X - pinnedEdge 8) = q11EdgeS002G019082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082P08LogArgument_exact : q11EdgeS002G019082P08U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082P08LogArgument := by
  have hBridge1 : q11EdgeS002G019082P08U = N3.frac (1435266725233709624471) (1257308437913362645000) := rfl
  have hInt2 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1435266725233709624471 : Int) * (1435266725233709624471 : Int) * (1580824508048140089032503051281396025000000 : Int) = (2059990572563096919685564243520375842029841 : Int) * 1257308437913362645000 * 1257308437913362645000 := rfl
  have hBridge6 : (q11EdgeS002G019082P08U * q11EdgeS002G019082P08U) = N3.frac (2059990572563096919685564243520375842029841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08U ^ 2) = (q11EdgeS002G019082P08U * q11EdgeS002G019082P08U) := pow_two q11EdgeS002G019082P08U
  have hBridge8 : (q11EdgeS002G019082P08U ^ 2) = N3.frac (2059990572563096919685564243520375842029841) (1580824508048140089032503051281396025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2059990572563096919685564243520375842029841 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 1580824508048140089032503051281396025000000) * (1580824508048140089032503051281396025000000 : Int) = (2107898296639928227991189243520375842029841 : Int) * 1580824508048140089032503051281396025000000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082P08U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (2107898296639928227991189243520375842029841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082P08LogArgument = N3.frac (2107898296639928227991189243520375842029841) (1580824508048140089032503051281396025000000) := rfl
  have hInt23 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2107898296639928227991189243520375842029841 : Int) * 1580824508048140089032503051281396025000000 = (2107898296639928227991189243520375842029841 : Int) * 1580824508048140089032503051281396025000000 := rfl
  have hBridge26 : ((q11EdgeS002G019082P08U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082P08AtanArgument_exact : q11EdgeS002G019082P08U / q11EdgeS002G019082Y = q11EdgeS002G019082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G019082P08U = N3.frac (1435266725233709624471) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1435266725233709624471 : Int) * 251461687582672529 * (218878331675000000000 : Int) = (1435266725233709624471 : Int) * 1257308437913362645000 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082P08U / q11EdgeS002G019082Y) = N3.frac (1435266725233709624471) (218878331675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082P08AtanArgument = N3.frac (1435266725233709624471) (218878331675000000000) := rfl
  have hInt10 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1435266725233709624471 : Int) * 218878331675000000000 = (1435266725233709624471 : Int) * 218878331675000000000 := rfl
  have hBridge13 : (q11EdgeS002G019082P08U / q11EdgeS002G019082Y) = q11EdgeS002G019082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082P08LogK : Int := 1
def q11EdgeS002G019082P08LogDown : Rat := ((733053756291 : Rat) / 1099511627776)
def q11EdgeS002G019082P08LogUp : Rat := ((183263439073 : Rat) / 274877906944)
def q11EdgeS002G019082P08LogY : Rat := ((-366457871485 : Rat) / 1832565384067)
theorem q11EdgeS002G019082P08LogK_exact : logRed q11EdgeS002G019082P08LogArgument = q11EdgeS002G019082P08LogK := by
  have hBridge1 : q11EdgeS002G019082P08LogArgument = N3.frac (2107898296639928227991189243520375842029841) (1580824508048140089032503051281396025000000) := rfl
  have hInt2 : (1580824508048140089032503051281396025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (51241902644797335259458710160092902451761 : Int) * 2107898296639928227991189243520375842029841 + (-68326824863641395914448958757492529966073 : Int) * 1580824508048140089032503051281396025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082P08LogArgument.num = (2107898296639928227991189243520375842029841 : Int) ∧ q11EdgeS002G019082P08LogArgument.den = (1580824508048140089032503051281396025000000 : Nat) := N3.canonical hInt2 (51241902644797335259458710160092902451761) (-68326824863641395914448958757492529966073) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2107898296639928227991189243520375842029841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2107898296639928227991189243520375842029841 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2107898296639928227991189243520375842029841 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1580824508048140089032503051281396025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1580824508048140089032503051281396025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1580824508048140089032503051281396025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2107898296639928227991189243520375842029841 : Int) * 1 * (1580824508048140089032503051281396025000000 : Int) = (2107898296639928227991189243520375842029841 : Int) * 1580824508048140089032503051281396025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082P08LogArgument / pow2z (0 : Int)) = N3.frac (2107898296639928227991189243520375842029841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt41 : (4 : Int) * 1580824508048140089032503051281396025000000 < (2107898296639928227991189243520375842029841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396857727224327843555525435543426089522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G019082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G019082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2107898296639928227991189243520375842029841 : Int) - (Nat.log2 1580824508048140089032503051281396025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G019082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G019082P08LogDown_exact : rdn (q11EdgeS002G019082P08LogArgument / pow2z q11EdgeS002G019082P08LogK) = q11EdgeS002G019082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G019082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P08LogArgument = N3.frac (2107898296639928227991189243520375842029841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3161649016096280178065006102562792050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2107898296639928227991189243520375842029841 : Int) * 1 * (3161649016096280178065006102562792050000000 : Int) = (2107898296639928227991189243520375842029841 : Int) * 1580824508048140089032503051281396025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P08LogArgument / pow2z q11EdgeS002G019082P08LogK) = N3.frac (2107898296639928227991189243520375842029841) (3161649016096280178065006102562792050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3161649016096280178065006102562792050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733053756291 : Int) * 3161649016096280178065006102562792050000000 ≤ (2107898296639928227991189243520375842029841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1702691471484664265657788748324827326463616 rfl
  have hInt18 : (2107898296639928227991189243520375842029841 : Int) * 1099511627776 < ((733053756291 : Int)+1) * 3161649016096280178065006102562792050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1458957544611615912407217354237964723536383 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082P08LogArgument / pow2z q11EdgeS002G019082P08LogK)) = N3.frac (733053756291) 1099511627776 := root129_rdn_cert (733053756291 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P08LogDown = N3.frac (733053756291) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733053756291 : Int) * 1099511627776 = (733053756291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082P08LogArgument / pow2z q11EdgeS002G019082P08LogK)) = q11EdgeS002G019082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P08LogUp_exact : rup (q11EdgeS002G019082P08LogArgument / pow2z q11EdgeS002G019082P08LogK) = q11EdgeS002G019082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G019082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P08LogArgument = N3.frac (2107898296639928227991189243520375842029841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3161649016096280178065006102562792050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2107898296639928227991189243520375842029841 : Int) * 1 * (3161649016096280178065006102562792050000000 : Int) = (2107898296639928227991189243520375842029841 : Int) * 1580824508048140089032503051281396025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P08LogArgument / pow2z q11EdgeS002G019082P08LogK) = N3.frac (2107898296639928227991189243520375842029841) (3161649016096280178065006102562792050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3161649016096280178065006102562792050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733053756292 : Int)-1) * 3161649016096280178065006102562792050000000 < (2107898296639928227991189243520375842029841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1702691471484664265657788748324827326463615 rfl
  have hInt18 : (2107898296639928227991189243520375842029841 : Int) * 1099511627776 ≤ (733053756292 : Int) * 3161649016096280178065006102562792050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1458957544611615912407217354237964723536384 rfl
  have hBridge19 : (rup (q11EdgeS002G019082P08LogArgument / pow2z q11EdgeS002G019082P08LogK)) = N3.frac (733053756292) 1099511627776 := root129_rup_cert (733053756292 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P08LogUp = N3.frac (183263439073) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733053756292 : Int) * 274877906944 = (183263439073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082P08LogArgument / pow2z q11EdgeS002G019082P08LogK)) = q11EdgeS002G019082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P08LogY_exact : logCoordinate q11EdgeS002G019082P08LogDown = q11EdgeS002G019082P08LogY := by
  have hBridge1 : q11EdgeS002G019082P08LogDown = N3.frac (733053756291) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733053756291 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-366457871485 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082P08LogDown - (1 : Rat)) = N3.frac (-366457871485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733053756291 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1832565384067 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082P08LogDown + (1 : Rat)) = N3.frac (1832565384067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-366457871485 : Int) * 1099511627776 * (1832565384067 : Int) = (-366457871485 : Int) * 1099511627776 * (1832565384067 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082P08LogDown - (1 : Rat)) / (q11EdgeS002G019082P08LogDown + (1 : Rat))) = N3.frac (-366457871485) (1832565384067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082P08LogDown = ((q11EdgeS002G019082P08LogDown - (1 : Rat)) / (q11EdgeS002G019082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082P08LogDown = N3.frac (-366457871485) (1832565384067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt23 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-366457871485 : Int) * 1832565384067 = (-366457871485 : Int) * 1832565384067 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082P08LogDown = q11EdgeS002G019082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082P08LogH0 : Rat := ((300068019063546578967391218026633441106894871117969721011140396800663273611662371241752705928665216693762507922387350451239132 : Rat) / 296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157)
def q11EdgeS002G019082P08LogH1 : Rat := ((30108185394774744629745487900482385969675055101037993816289931893281785767191177626066173793735196711 : Rat) / 88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213)
def q11EdgeS002G019082P08LogH2 : Rat := ((27021417177906300704139504447324752996404415061312489736695712637601982160992 : Rat) / 131238153588358740297850300108708393636307038631958904506440559651079563735585)
def q11EdgeS002G019082P08LogH3 : Rat := ((1152399370367740434409332086640709255933319775269279 : Rat) / 7815758825840680212592923324108078588864317350550853)
def q11EdgeS002G019082P08LogH4 : Rat := ((38149877099846794377012404 : Rat) / 332471292801182490528588411)
def q11EdgeS002G019082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P08LogP1 : Rat := ((134291371573316776105225 : Rat) / 3358295886880631217460489)
def q11EdgeS002G019082P08LogP2 : Rat := ((18034172479042633089633536790638691520272300625 : Rat) / 11278151263839365386136974493662451066182276119121)
def q11EdgeS002G019082P08LogP3 : Rat := ((2421833757400397590467149311800689251046492056311417226648437833265625 : Rat) / 37875369000969333419293015904389146792585003934187274027832773348074910169)
def q11EdgeS002G019082P08LogP4 : Rat := ((325231377003858710424529556350672252077092305304726400595075754635822730100230547630375390625 : Rat) / 127196695930041474749262937404840788268987705599816969529109255140503247536175323449573812981812641)
def q11EdgeS002G019082P08LogP5 : Rat := ((43675767696526663065317353217693442871189186933419632772333414315847388764316715667500693650649814872271875478515625 : Rat) / 427164140766664609653646654299999394814371578947620187412197381200501924932212097576052591159607448670569786475996018241449)
def q11EdgeS002G019082P08LogP6 : Rat := ((5865278748484127850789925436208354385551421629246368668163537788793388815032741780967573045922170747760562699708534540922718487851806640625 : Rat) / 1434543576959588721880449000280973598506578651601713038854460950418201488566995007204622501911581024254918113613761243391287656614480363157419608561)
theorem q11EdgeS002G019082P08LogH6_exact : hsum (q11EdgeS002G019082P08LogY ^ 2) 6 0 = q11EdgeS002G019082P08LogH6 := by
  have hBridge1 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt2 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge6 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge8 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082P08LogH5_exact : hsum (q11EdgeS002G019082P08LogY ^ 2) 5 1 = q11EdgeS002G019082P08LogH5 := by
  have hBridge1 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt2 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge6 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge8 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134291371573316776105225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3358295886880631217460489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH6)) = q11EdgeS002G019082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P08LogY ^ 2) 5 0 q11EdgeS002G019082P08LogH6 q11EdgeS002G019082P08LogH5 q11EdgeS002G019082P08LogH6_exact hBridge32
theorem q11EdgeS002G019082P08LogH4_exact : hsum (q11EdgeS002G019082P08LogY ^ 2) 4 2 = q11EdgeS002G019082P08LogH4 := by
  have hBridge1 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt2 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge6 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge8 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P08LogH4 = N3.frac (38149877099846794377012404) (332471292801182490528588411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36941254755686943392065379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134291371573316776105225 : Int) * (1 : Int) * (36941254755686943392065379 : Int) = (134291371573316776105225 : Int) * 3358295886880631217460489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH5) = N3.frac (134291371573316776105225) (36941254755686943392065379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36941254755686943392065379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332471292801182490528588411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36941254755686943392065379 + (134291371573316776105225 : Int) * 9) * (332471292801182490528588411 : Int) = (38149877099846794377012404 : Int) * 9 * 36941254755686943392065379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH5)) = N3.frac (38149877099846794377012404) (332471292801182490528588411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332471292801182490528588411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332471292801182490528588411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38149877099846794377012404 : Int) * 332471292801182490528588411 = (38149877099846794377012404 : Int) * 332471292801182490528588411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH5)) = q11EdgeS002G019082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P08LogY ^ 2) 4 1 q11EdgeS002G019082P08LogH5 q11EdgeS002G019082P08LogH4 q11EdgeS002G019082P08LogH5_exact hBridge32
theorem q11EdgeS002G019082P08LogH3_exact : hsum (q11EdgeS002G019082P08LogY ^ 2) 3 3 = q11EdgeS002G019082P08LogH3 := by
  have hBridge1 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt2 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge6 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge8 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P08LogH3 = N3.frac (1152399370367740434409332086640709255933319775269279) (7815758825840680212592923324108078588864317350550853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P08LogH4 = N3.frac (38149877099846794377012404) (332471292801182490528588411) := rfl
  have hInt19 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332471292801182490528588411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1116536975120097173227560474872582655552045335792979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134291371573316776105225 : Int) * (38149877099846794377012404 : Int) * (1116536975120097173227560474872582655552045335792979 : Int) = (5123199321091894454538801681160942911610634210900 : Int) * 3358295886880631217460489 * 332471292801182490528588411 := rfl
  have hBridge23 : ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH4) = N3.frac (5123199321091894454538801681160942911610634210900) (1116536975120097173227560474872582655552045335792979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1116536975120097173227560474872582655552045335792979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7815758825840680212592923324108078588864317350550853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1116536975120097173227560474872582655552045335792979 + (5123199321091894454538801681160942911610634210900 : Int) * 7) * (7815758825840680212592923324108078588864317350550853 : Int) = (1152399370367740434409332086640709255933319775269279 : Int) * 7 * 1116536975120097173227560474872582655552045335792979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH4)) = N3.frac (1152399370367740434409332086640709255933319775269279) (7815758825840680212592923324108078588864317350550853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7815758825840680212592923324108078588864317350550853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7815758825840680212592923324108078588864317350550853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1152399370367740434409332086640709255933319775269279 : Int) * 7815758825840680212592923324108078588864317350550853 = (1152399370367740434409332086640709255933319775269279 : Int) * 7815758825840680212592923324108078588864317350550853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH4)) = q11EdgeS002G019082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P08LogY ^ 2) 3 2 q11EdgeS002G019082P08LogH4 q11EdgeS002G019082P08LogH3 q11EdgeS002G019082P08LogH4_exact hBridge32
theorem q11EdgeS002G019082P08LogH2_exact : hsum (q11EdgeS002G019082P08LogY ^ 2) 2 4 = q11EdgeS002G019082P08LogH2 := by
  have hBridge1 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt2 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge6 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge8 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P08LogH2 = N3.frac (27021417177906300704139504447324752996404415061312489736695712637601982160992) (131238153588358740297850300108708393636307038631958904506440559651079563735585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P08LogH3 = N3.frac (1152399370367740434409332086640709255933319775269279) (7815758825840680212592923324108078588864317350550853) := rfl
  have hInt19 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7815758825840680212592923324108078588864317350550853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26247630717671748059570060021741678727261407726391780901288111930215912747117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134291371573316776105225 : Int) * (1152399370367740434409332086640709255933319775269279 : Int) * (26247630717671748059570060021741678727261407726391780901288111930215912747117 : Int) = (154757292046910528913888885116614853828601466984141767081520141477213882775 : Int) * 3358295886880631217460489 * 7815758825840680212592923324108078588864317350550853 := rfl
  have hBridge23 : ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH3) = N3.frac (154757292046910528913888885116614853828601466984141767081520141477213882775) (26247630717671748059570060021741678727261407726391780901288111930215912747117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26247630717671748059570060021741678727261407726391780901288111930215912747117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131238153588358740297850300108708393636307038631958904506440559651079563735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26247630717671748059570060021741678727261407726391780901288111930215912747117 + (154757292046910528913888885116614853828601466984141767081520141477213882775 : Int) * 5) * (131238153588358740297850300108708393636307038631958904506440559651079563735585 : Int) = (27021417177906300704139504447324752996404415061312489736695712637601982160992 : Int) * 5 * 26247630717671748059570060021741678727261407726391780901288111930215912747117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH3)) = N3.frac (27021417177906300704139504447324752996404415061312489736695712637601982160992) (131238153588358740297850300108708393636307038631958904506440559651079563735585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131238153588358740297850300108708393636307038631958904506440559651079563735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131238153588358740297850300108708393636307038631958904506440559651079563735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27021417177906300704139504447324752996404415061312489736695712637601982160992 : Int) * 131238153588358740297850300108708393636307038631958904506440559651079563735585 = (27021417177906300704139504447324752996404415061312489736695712637601982160992 : Int) * 131238153588358740297850300108708393636307038631958904506440559651079563735585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH3)) = q11EdgeS002G019082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P08LogY ^ 2) 2 3 q11EdgeS002G019082P08LogH3 q11EdgeS002G019082P08LogH2 q11EdgeS002G019082P08LogH3_exact hBridge32
theorem q11EdgeS002G019082P08LogH1_exact : hsum (q11EdgeS002G019082P08LogY ^ 2) 1 5 = q11EdgeS002G019082P08LogH1 := by
  have hBridge1 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt2 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge6 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge8 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P08LogH1 = N3.frac (30108185394774744629745487900482385969675055101037993816289931893281785767191177626066173793735196711) (88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P08LogH2 = N3.frac (27021417177906300704139504447324752996404415061312489736695712637601982160992) (131238153588358740297850300108708393636307038631958904506440559651079563735585) := rfl
  have hInt19 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131238153588358740297850300108708393636307038631958904506440559651079563735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134291371573316776105225 : Int) * (27021417177906300704139504447324752996404415061312489736695712637601982160992 : Int) * (88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 : Int) = (725748634935163962665749359964163879538895107480273855065693955825535586334677909214622994936476640 : Int) * 3358295886880631217460489 * 131238153588358740297850300108708393636307038631958904506440559651079563735585 := rfl
  have hBridge23 : ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH2) = N3.frac (725748634935163962665749359964163879538895107480273855065693955825535586334677909214622994936476640) (88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 + (725748634935163962665749359964163879538895107480273855065693955825535586334677909214622994936476640 : Int) * 3) * (88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 : Int) = (30108185394774744629745487900482385969675055101037993816289931893281785767191177626066173793735196711 : Int) * 3 * 88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH2)) = N3.frac (30108185394774744629745487900482385969675055101037993816289931893281785767191177626066173793735196711) (88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30108185394774744629745487900482385969675055101037993816289931893281785767191177626066173793735196711 : Int) * 88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 = (30108185394774744629745487900482385969675055101037993816289931893281785767191177626066173793735196711 : Int) * 88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH2)) = q11EdgeS002G019082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P08LogY ^ 2) 1 4 q11EdgeS002G019082P08LogH2 q11EdgeS002G019082P08LogH1 q11EdgeS002G019082P08LogH2_exact hBridge32
theorem q11EdgeS002G019082P08LogH0_exact : hsum (q11EdgeS002G019082P08LogY ^ 2) 0 6 = q11EdgeS002G019082P08LogH0 := by
  have hBridge1 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt2 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge6 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge8 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P08LogH0 = N3.frac (300068019063546578967391218026633441106894871117969721011140396800663273611662371241752705928665216693762507922387350451239132) (296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P08LogH1 = N3.frac (30108185394774744629745487900482385969675055101037993816289931893281785767191177626066173793735196711) (88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213) := rfl
  have hInt19 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134291371573316776105225 : Int) * (30108185394774744629745487900482385969675055101037993816289931893281785767191177626066173793735196711 : Int) * (296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 : Int) = (4043269512248004477414086596733860500535366907268931134487611628715439633639387621548260255057254765057645894522109809914975 : Int) * 3358295886880631217460489 * 88147310279518742001239215621554666270408479980673159883672713812368750542569499150554652396396160213 := rfl
  have hBridge23 : ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH1) = N3.frac (4043269512248004477414086596733860500535366907268931134487611628715439633639387621548260255057254765057645894522109809914975) (296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 + (4043269512248004477414086596733860500535366907268931134487611628715439633639387621548260255057254765057645894522109809914975 : Int) * 1) * (296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 : Int) = (300068019063546578967391218026633441106894871117969721011140396800663273611662371241752705928665216693762507922387350451239132 : Int) * 1 * 296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH1)) = N3.frac (300068019063546578967391218026633441106894871117969721011140396800663273611662371241752705928665216693762507922387350451239132) (296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (300068019063546578967391218026633441106894871117969721011140396800663273611662371241752705928665216693762507922387350451239132 : Int) * 296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 = (300068019063546578967391218026633441106894871117969721011140396800663273611662371241752705928665216693762507922387350451239132 : Int) * 296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P08LogY ^ 2) * q11EdgeS002G019082P08LogH1)) = q11EdgeS002G019082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P08LogY ^ 2) 0 5 q11EdgeS002G019082P08LogH1 q11EdgeS002G019082P08LogH0 q11EdgeS002G019082P08LogH1_exact hBridge32
theorem q11EdgeS002G019082P08LogP0_exact : (q11EdgeS002G019082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P08LogP0 := by
  have hBridge1 : q11EdgeS002G019082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082P08LogP1_exact : (q11EdgeS002G019082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P08LogP1 := by
  have hBridge1 : q11EdgeS002G019082P08LogP1 = N3.frac (134291371573316776105225) (3358295886880631217460489) := rfl
  have hBridge2 : q11EdgeS002G019082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt4 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge8 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge10 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134291371573316776105225 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1 * 3358295886880631217460489 := rfl
  have hBridge15 : (q11EdgeS002G019082P08LogP0 * (q11EdgeS002G019082P08LogY ^ 2)) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134291371573316776105225 : Int) * 3358295886880631217460489 = (134291371573316776105225 : Int) * 3358295886880631217460489 := rfl
  have hBridge19 : (q11EdgeS002G019082P08LogP0 * (q11EdgeS002G019082P08LogY ^ 2)) = q11EdgeS002G019082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P08LogY ^ 2) 0 q11EdgeS002G019082P08LogP0 q11EdgeS002G019082P08LogP1 q11EdgeS002G019082P08LogP0_exact hBridge19
theorem q11EdgeS002G019082P08LogP2_exact : (q11EdgeS002G019082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P08LogP2 := by
  have hBridge1 : q11EdgeS002G019082P08LogP2 = N3.frac (18034172479042633089633536790638691520272300625) (11278151263839365386136974493662451066182276119121) := rfl
  have hBridge2 : q11EdgeS002G019082P08LogP1 = N3.frac (134291371573316776105225) (3358295886880631217460489) := rfl
  have hBridge3 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt4 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge8 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge10 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge9.trans hBridge8
  have hInt11 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11278151263839365386136974493662451066182276119121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134291371573316776105225 : Int) * (134291371573316776105225 : Int) * (11278151263839365386136974493662451066182276119121 : Int) = (18034172479042633089633536790638691520272300625 : Int) * 3358295886880631217460489 * 3358295886880631217460489 := rfl
  have hBridge15 : (q11EdgeS002G019082P08LogP1 * (q11EdgeS002G019082P08LogY ^ 2)) = N3.frac (18034172479042633089633536790638691520272300625) (11278151263839365386136974493662451066182276119121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11278151263839365386136974493662451066182276119121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11278151263839365386136974493662451066182276119121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18034172479042633089633536790638691520272300625 : Int) * 11278151263839365386136974493662451066182276119121 = (18034172479042633089633536790638691520272300625 : Int) * 11278151263839365386136974493662451066182276119121 := rfl
  have hBridge19 : (q11EdgeS002G019082P08LogP1 * (q11EdgeS002G019082P08LogY ^ 2)) = q11EdgeS002G019082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P08LogY ^ 2) 1 q11EdgeS002G019082P08LogP1 q11EdgeS002G019082P08LogP2 q11EdgeS002G019082P08LogP1_exact hBridge19
theorem q11EdgeS002G019082P08LogP3_exact : (q11EdgeS002G019082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P08LogP3 := by
  have hBridge1 : q11EdgeS002G019082P08LogP3 = N3.frac (2421833757400397590467149311800689251046492056311417226648437833265625) (37875369000969333419293015904389146792585003934187274027832773348074910169) := rfl
  have hBridge2 : q11EdgeS002G019082P08LogP2 = N3.frac (18034172479042633089633536790638691520272300625) (11278151263839365386136974493662451066182276119121) := rfl
  have hBridge3 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt4 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge8 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge10 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge9.trans hBridge8
  have hInt11 : (11278151263839365386136974493662451066182276119121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37875369000969333419293015904389146792585003934187274027832773348074910169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18034172479042633089633536790638691520272300625 : Int) * (134291371573316776105225 : Int) * (37875369000969333419293015904389146792585003934187274027832773348074910169 : Int) = (2421833757400397590467149311800689251046492056311417226648437833265625 : Int) * 11278151263839365386136974493662451066182276119121 * 3358295886880631217460489 := rfl
  have hBridge15 : (q11EdgeS002G019082P08LogP2 * (q11EdgeS002G019082P08LogY ^ 2)) = N3.frac (2421833757400397590467149311800689251046492056311417226648437833265625) (37875369000969333419293015904389146792585003934187274027832773348074910169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37875369000969333419293015904389146792585003934187274027832773348074910169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37875369000969333419293015904389146792585003934187274027832773348074910169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2421833757400397590467149311800689251046492056311417226648437833265625 : Int) * 37875369000969333419293015904389146792585003934187274027832773348074910169 = (2421833757400397590467149311800689251046492056311417226648437833265625 : Int) * 37875369000969333419293015904389146792585003934187274027832773348074910169 := rfl
  have hBridge19 : (q11EdgeS002G019082P08LogP2 * (q11EdgeS002G019082P08LogY ^ 2)) = q11EdgeS002G019082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P08LogY ^ 2) 2 q11EdgeS002G019082P08LogP2 q11EdgeS002G019082P08LogP3 q11EdgeS002G019082P08LogP2_exact hBridge19
theorem q11EdgeS002G019082P08LogP4_exact : (q11EdgeS002G019082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P08LogP4 := by
  have hBridge1 : q11EdgeS002G019082P08LogP4 = N3.frac (325231377003858710424529556350672252077092305304726400595075754635822730100230547630375390625) (127196695930041474749262937404840788268987705599816969529109255140503247536175323449573812981812641) := rfl
  have hBridge2 : q11EdgeS002G019082P08LogP3 = N3.frac (2421833757400397590467149311800689251046492056311417226648437833265625) (37875369000969333419293015904389146792585003934187274027832773348074910169) := rfl
  have hBridge3 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt4 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge8 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge10 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge9.trans hBridge8
  have hInt11 : (37875369000969333419293015904389146792585003934187274027832773348074910169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127196695930041474749262937404840788268987705599816969529109255140503247536175323449573812981812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2421833757400397590467149311800689251046492056311417226648437833265625 : Int) * (134291371573316776105225 : Int) * (127196695930041474749262937404840788268987705599816969529109255140503247536175323449573812981812641 : Int) = (325231377003858710424529556350672252077092305304726400595075754635822730100230547630375390625 : Int) * 37875369000969333419293015904389146792585003934187274027832773348074910169 * 3358295886880631217460489 := rfl
  have hBridge15 : (q11EdgeS002G019082P08LogP3 * (q11EdgeS002G019082P08LogY ^ 2)) = N3.frac (325231377003858710424529556350672252077092305304726400595075754635822730100230547630375390625) (127196695930041474749262937404840788268987705599816969529109255140503247536175323449573812981812641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127196695930041474749262937404840788268987705599816969529109255140503247536175323449573812981812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127196695930041474749262937404840788268987705599816969529109255140503247536175323449573812981812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325231377003858710424529556350672252077092305304726400595075754635822730100230547630375390625 : Int) * 127196695930041474749262937404840788268987705599816969529109255140503247536175323449573812981812641 = (325231377003858710424529556350672252077092305304726400595075754635822730100230547630375390625 : Int) * 127196695930041474749262937404840788268987705599816969529109255140503247536175323449573812981812641 := rfl
  have hBridge19 : (q11EdgeS002G019082P08LogP3 * (q11EdgeS002G019082P08LogY ^ 2)) = q11EdgeS002G019082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P08LogY ^ 2) 3 q11EdgeS002G019082P08LogP3 q11EdgeS002G019082P08LogP4 q11EdgeS002G019082P08LogP3_exact hBridge19
theorem q11EdgeS002G019082P08LogP5_exact : (q11EdgeS002G019082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P08LogP5 := by
  have hBridge1 : q11EdgeS002G019082P08LogP5 = N3.frac (43675767696526663065317353217693442871189186933419632772333414315847388764316715667500693650649814872271875478515625) (427164140766664609653646654299999394814371578947620187412197381200501924932212097576052591159607448670569786475996018241449) := rfl
  have hBridge2 : q11EdgeS002G019082P08LogP4 = N3.frac (325231377003858710424529556350672252077092305304726400595075754635822730100230547630375390625) (127196695930041474749262937404840788268987705599816969529109255140503247536175323449573812981812641) := rfl
  have hBridge3 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt4 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge8 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge10 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge9.trans hBridge8
  have hInt11 : (127196695930041474749262937404840788268987705599816969529109255140503247536175323449573812981812641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427164140766664609653646654299999394814371578947620187412197381200501924932212097576052591159607448670569786475996018241449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (325231377003858710424529556350672252077092305304726400595075754635822730100230547630375390625 : Int) * (134291371573316776105225 : Int) * (427164140766664609653646654299999394814371578947620187412197381200501924932212097576052591159607448670569786475996018241449 : Int) = (43675767696526663065317353217693442871189186933419632772333414315847388764316715667500693650649814872271875478515625 : Int) * 127196695930041474749262937404840788268987705599816969529109255140503247536175323449573812981812641 * 3358295886880631217460489 := rfl
  have hBridge15 : (q11EdgeS002G019082P08LogP4 * (q11EdgeS002G019082P08LogY ^ 2)) = N3.frac (43675767696526663065317353217693442871189186933419632772333414315847388764316715667500693650649814872271875478515625) (427164140766664609653646654299999394814371578947620187412197381200501924932212097576052591159607448670569786475996018241449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427164140766664609653646654299999394814371578947620187412197381200501924932212097576052591159607448670569786475996018241449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427164140766664609653646654299999394814371578947620187412197381200501924932212097576052591159607448670569786475996018241449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43675767696526663065317353217693442871189186933419632772333414315847388764316715667500693650649814872271875478515625 : Int) * 427164140766664609653646654299999394814371578947620187412197381200501924932212097576052591159607448670569786475996018241449 = (43675767696526663065317353217693442871189186933419632772333414315847388764316715667500693650649814872271875478515625 : Int) * 427164140766664609653646654299999394814371578947620187412197381200501924932212097576052591159607448670569786475996018241449 := rfl
  have hBridge19 : (q11EdgeS002G019082P08LogP4 * (q11EdgeS002G019082P08LogY ^ 2)) = q11EdgeS002G019082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P08LogY ^ 2) 4 q11EdgeS002G019082P08LogP4 q11EdgeS002G019082P08LogP5 q11EdgeS002G019082P08LogP4_exact hBridge19
theorem q11EdgeS002G019082P08LogP6_exact : (q11EdgeS002G019082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P08LogP6 := by
  have hBridge1 : q11EdgeS002G019082P08LogP6 = N3.frac (5865278748484127850789925436208354385551421629246368668163537788793388815032741780967573045922170747760562699708534540922718487851806640625) (1434543576959588721880449000280973598506578651601713038854460950418201488566995007204622501911581024254918113613761243391287656614480363157419608561) := rfl
  have hBridge2 : q11EdgeS002G019082P08LogP5 = N3.frac (43675767696526663065317353217693442871189186933419632772333414315847388764316715667500693650649814872271875478515625) (427164140766664609653646654299999394814371578947620187412197381200501924932212097576052591159607448670569786475996018241449) := rfl
  have hBridge3 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hInt4 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge8 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge10 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge9.trans hBridge8
  have hInt11 : (427164140766664609653646654299999394814371578947620187412197381200501924932212097576052591159607448670569786475996018241449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1434543576959588721880449000280973598506578651601713038854460950418201488566995007204622501911581024254918113613761243391287656614480363157419608561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43675767696526663065317353217693442871189186933419632772333414315847388764316715667500693650649814872271875478515625 : Int) * (134291371573316776105225 : Int) * (1434543576959588721880449000280973598506578651601713038854460950418201488566995007204622501911581024254918113613761243391287656614480363157419608561 : Int) = (5865278748484127850789925436208354385551421629246368668163537788793388815032741780967573045922170747760562699708534540922718487851806640625 : Int) * 427164140766664609653646654299999394814371578947620187412197381200501924932212097576052591159607448670569786475996018241449 * 3358295886880631217460489 := rfl
  have hBridge15 : (q11EdgeS002G019082P08LogP5 * (q11EdgeS002G019082P08LogY ^ 2)) = N3.frac (5865278748484127850789925436208354385551421629246368668163537788793388815032741780967573045922170747760562699708534540922718487851806640625) (1434543576959588721880449000280973598506578651601713038854460950418201488566995007204622501911581024254918113613761243391287656614480363157419608561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1434543576959588721880449000280973598506578651601713038854460950418201488566995007204622501911581024254918113613761243391287656614480363157419608561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1434543576959588721880449000280973598506578651601713038854460950418201488566995007204622501911581024254918113613761243391287656614480363157419608561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5865278748484127850789925436208354385551421629246368668163537788793388815032741780967573045922170747760562699708534540922718487851806640625 : Int) * 1434543576959588721880449000280973598506578651601713038854460950418201488566995007204622501911581024254918113613761243391287656614480363157419608561 = (5865278748484127850789925436208354385551421629246368668163537788793388815032741780967573045922170747760562699708534540922718487851806640625 : Int) * 1434543576959588721880449000280973598506578651601713038854460950418201488566995007204622501911581024254918113613761243391287656614480363157419608561 := rfl
  have hBridge19 : (q11EdgeS002G019082P08LogP5 * (q11EdgeS002G019082P08LogY ^ 2)) = q11EdgeS002G019082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P08LogY ^ 2) 5 q11EdgeS002G019082P08LogP5 q11EdgeS002G019082P08LogP6 q11EdgeS002G019082P08LogP5_exact hBridge19
def q11EdgeS002G019082P08LogPositive : QI := ⟨((316378786529 : Rat) / 1099511627776), ((316378790277 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P08LogPositive_exact : logPos q11EdgeS002G019082P08LogArgument q11EdgeS002G019082P08LogK = q11EdgeS002G019082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082P08LogArgument q11EdgeS002G019082P08LogK q11EdgeS002G019082P08LogDown q11EdgeS002G019082P08LogUp q11EdgeS002G019082P08LogY q11EdgeS002G019082P08LogH0 q11EdgeS002G019082P08LogP6 q11EdgeS002G019082P08LogPositive
    q11EdgeS002G019082P08LogDown_exact q11EdgeS002G019082P08LogUp_exact q11EdgeS002G019082P08LogY_exact q11EdgeS002G019082P08LogH0_exact q11EdgeS002G019082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P08LogDown = N3.frac (733053756291) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082P08LogUp = N3.frac (183263439073) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G019082P08LogY = N3.frac (-366457871485) (1832565384067) := rfl
  have hBridge7 : q11EdgeS002G019082P08LogH0 = N3.frac (300068019063546578967391218026633441106894871117969721011140396800663273611662371241752705928665216693762507922387350451239132) (296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157) := rfl
  have hBridge8 : q11EdgeS002G019082P08LogP6 = N3.frac (5865278748484127850789925436208354385551421629246368668163537788793388815032741780967573045922170747760562699708534540922718487851806640625) (1434543576959588721880449000280973598506578651601713038854460950418201488566995007204622501911581024254918113613761243391287656614480363157419608561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733053756291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733053756290 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1832565384067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1832565384066 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-366457871485 : Int) * 1 < (0 : Int) * 1832565384067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366457871484 rfl
  have hBridge16 : q11EdgeS002G019082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G019082P08LogY) = N3.frac (366457871485) (1832565384067) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-366457871485) (1832565384067))
  have hInt18 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-366457871485 : Int) * (300068019063546578967391218026633441106894871117969721011140396800663273611662371241752705928665216693762507922387350451239132 : Int) * (542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519 : Int) = (-109962287566747682283543654981321652868353796827554586296421791784069367083941961037720572975357795556752497729333518026049846593458951020 : Int) * 1832565384067 * 296024749551298574489977131429899580606359504210700789876652785171947833978022983620204445673607961928704862027865240641324157 := rfl
  have hBridge22 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogH0) = N3.frac (-109962287566747682283543654981321652868353796827554586296421791784069367083941961037720572975357795556752497729333518026049846593458951020) (542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-109962287566747682283543654981321652868353796827554586296421791784069367083941961037720572975357795556752497729333518026049846593458951020 : Int) * (542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519 : Int) = (-219924575133495364567087309962643305736707593655109172592843583568138734167883922075441145950715591113504995458667036052099693186917902040 : Int) * 1 * 542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogH0)) = N3.frac (-219924575133495364567087309962643305736707593655109172592843583568138734167883922075441145950715591113504995458667036052099693186917902040) (542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1434543576959588721880449000280973598506578651601713038854460950418201488566995007204622501911581024254918113613761243391287656614480363157419608561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2628894901071796678251206668658308573459895364298636239763446925319385255163166314838010467273346921388903255388237514291794530005391619663206301743265766197587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (366457871485 : Int) * (5865278748484127850789925436208354385551421629246368668163537788793388815032741780967573045922170747760562699708534540922718487851806640625 : Int) * (2628894901071796678251206668658308573459895364298636239763446925319385255163166314838010467273346921388903255388237514291794530005391619663206301743265766197587 : Int) = (2149377565835698162507083751234773697103739008269415086800804341968588751596904923637004902214896851195066637361074797755141044938030891635225830078125 : Int) * 1832565384067 * 1434543576959588721880449000280973598506578651601713038854460950418201488566995007204622501911581024254918113613761243391287656614480363157419608561 := rfl
  have hBridge32 : ((-q11EdgeS002G019082P08LogY) * q11EdgeS002G019082P08LogP6) = N3.frac (2149377565835698162507083751234773697103739008269415086800804341968588751596904923637004902214896851195066637361074797755141044938030891635225830078125) (2628894901071796678251206668658308573459895364298636239763446925319385255163166314838010467273346921388903255388237514291794530005391619663206301743265766197587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1832565384067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-366457871485 : Int) * (-366457871485 : Int) * (3358295886880631217460489 : Int) = (134291371573316776105225 : Int) * 1832565384067 * 1832565384067 := rfl
  have hBridge37 : (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) = N3.frac (134291371573316776105225) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G019082P08LogY ^ 2) = (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogY) := pow_two q11EdgeS002G019082P08LogY
  have hBridge39 : (q11EdgeS002G019082P08LogY ^ 2) = N3.frac (134291371573316776105225) (3358295886880631217460489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3358295886880631217460489 - (134291371573316776105225 : Int) * 1) * (3358295886880631217460489 : Int) = (3224004515307314441355264 : Int) * 1 * 3358295886880631217460489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G019082P08LogY ^ 2)) = N3.frac (3224004515307314441355264) (3358295886880631217460489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2628894901071796678251206668658308573459895364298636239763446925319385255163166314838010467273346921388903255388237514291794530005391619663206301743265766197587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3358295886880631217460489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2523770780422930507319038555037054845969968530892633288477908658877108739245200115301554753492753760065942601988958328528130630515395208288333791938287776038912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3224004515307314441355264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2149377565835698162507083751234773697103739008269415086800804341968588751596904923637004902214896851195066637361074797755141044938030891635225830078125 : Int) * 3358295886880631217460489 * (2523770780422930507319038555037054845969968530892633288477908658877108739245200115301554753492753760065942601988958328528130630515395208288333791938287776038912 : Int) = (2149377565835698162507083751234773697103739008269415086800804341968588751596904923637004902214896851195066637361074797755141044938030891635225830078125 : Int) * 2628894901071796678251206668658308573459895364298636239763446925319385255163166314838010467273346921388903255388237514291794530005391619663206301743265766197587 * (3224004515307314441355264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G019082P08LogY) * q11EdgeS002G019082P08LogP6) / ((1 : Rat) - (q11EdgeS002G019082P08LogY ^ 2))) = N3.frac (2149377565835698162507083751234773697103739008269415086800804341968588751596904923637004902214896851195066637361074797755141044938030891635225830078125) (2523770780422930507319038555037054845969968530892633288477908658877108739245200115301554753492753760065942601988958328528130630515395208288333791938287776038912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2523770780422930507319038555037054845969968530892633288477908658877108739245200115301554753492753760065942601988958328528130630515395208288333791938287776038912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1261885390211465253659519277518527422984984265446316644238954329438554369622600057650777376746376880032971300994479164264065315257697604144166895969143888019456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2149377565835698162507083751234773697103739008269415086800804341968588751596904923637004902214896851195066637361074797755141044938030891635225830078125 : Int) * (1261885390211465253659519277518527422984984265446316644238954329438554369622600057650777376746376880032971300994479164264065315257697604144166895969143888019456 : Int) = (2149377565835698162507083751234773697103739008269415086800804341968588751596904923637004902214896851195066637361074797755141044938030891635225830078125 : Int) * 1 * 2523770780422930507319038555037054845969968530892633288477908658877108739245200115301554753492753760065942601988958328528130630515395208288333791938287776038912 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G019082P08LogY) * q11EdgeS002G019082P08LogP6) / ((1 : Rat) - (q11EdgeS002G019082P08LogY ^ 2)))) = N3.frac (2149377565835698162507083751234773697103739008269415086800804341968588751596904923637004902214896851195066637361074797755141044938030891635225830078125) (1261885390211465253659519277518527422984984265446316644238954329438554369622600057650777376746376880032971300994479164264065315257697604144166895969143888019456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G019082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G019082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G019082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G019082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183263439073 : Int) * 1099511627776 - (733053756291 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G019082P08LogUp - q11EdgeS002G019082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733053756291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733053756291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733053756291 : Int) = (1 : Int) * 1099511627776 * (733053756291 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G019082P08LogUp - q11EdgeS002G019082P08LogDown) / q11EdgeS002G019082P08LogDown) = N3.frac (1) (733053756291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1261885390211465253659519277518527422984984265446316644238954329438554369622600057650777376746376880032971300994479164264065315257697604144166895969143888019456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-219924575133495364567087309962643305736707593655109172592843583568138734167883922075441145950715591113504995458667036052099693186917902040 : Int) * 1261885390211465253659519277518527422984984265446316644238954329438554369622600057650777376746376880032971300994479164264065315257697604144166895969143888019456 - (2149377565835698162507083751234773697103739008269415086800804341968588751596904923637004902214896851195066637361074797755141044938030891635225830078125 : Int) * 542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519) * (291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336 : Int) = (-118172971039411514548597012258639386516332031972679414902078664856667476441468310975740456040615116164855686216370959747920482208244882229903475897515926946436635 : Int) * 542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519 * 1261885390211465253659519277518527422984984265446316644238954329438554369622600057650777376746376880032971300994479164264065315257697604144166895969143888019456 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P08LogY) * q11EdgeS002G019082P08LogP6) / ((1 : Rat) - (q11EdgeS002G019082P08LogY ^ 2))))) = N3.frac (-118172971039411514548597012258639386516332031972679414902078664856667476441468310975740456040615116164855686216370959747920482208244882229903475897515926946436635) (291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G019082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (138995897836136090085672833016767423014417345675515720758055901575234441462908083590187823309141664165313897385465949509143394386543343809748913273273581568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-118172971039411514548597012258639386516332031972679414902078664856667476441468310975740456040615116164855686216370959747920482208244882229903475897515926946436635 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336) * (138995897836136090085672833016767423014417345675515720758055901575234441462908083590187823309141664165313897385465949509143394386543343809748913273273581568000000000000000000000 : Int) = (39995351007662756628449910229541358372167878630655034523901862605476166925425075864100669720629908987537845406737674416088896106309944190790971529823681849684466226107276541481 : Int) * 291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P08LogY) * q11EdgeS002G019082P08LogP6) / ((1 : Rat) - (q11EdgeS002G019082P08LogY ^ 2))))) + ((q11EdgeS002G019082P08LogK : Rat) * L2.lo)) = N3.frac (39995351007662756628449910229541358372167878630655034523901862605476166925425075864100669720629908987537845406737674416088896106309944190790971529823681849684466226107276541481) (138995897836136090085672833016767423014417345675515720758055901575234441462908083590187823309141664165313897385465949509143394386543343809748913273273581568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1261885390211465253659519277518527422984984265446316644238954329438554369622600057650777376746376880032971300994479164264065315257697604144166895969143888019456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-219924575133495364567087309962643305736707593655109172592843583568138734167883922075441145950715591113504995458667036052099693186917902040 : Int) * 1261885390211465253659519277518527422984984265446316644238954329438554369622600057650777376746376880032971300994479164264065315257697604144166895969143888019456 + (2149377565835698162507083751234773697103739008269415086800804341968588751596904923637004902214896851195066637361074797755141044938030891635225830078125 : Int) * 542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519) * (291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336 : Int) = (-118172970046399079132504461180366693445866583910751993081608894754695870451980307737970381320318851341573340964250173287103925645369719468533203962041593450342885 : Int) * 542484708854812958078814550500880861821135429576558596691528476815035825008424441415313210046916211277466139553985109171987581164150006519 * 1261885390211465253659519277518527422984984265446316644238954329438554369622600057650777376746376880032971300994479164264065315257697604144166895969143888019456 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P08LogY) * q11EdgeS002G019082P08LogP6) / ((1 : Rat) - (q11EdgeS002G019082P08LogY ^ 2))))) = N3.frac (-118172970046399079132504461180366693445866583910751993081608894754695870451980307737970381320318851341573340964250173287103925645369719468533203962041593450342885) (291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733053756291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-118172970046399079132504461180366693445866583910751993081608894754695870451980307737970381320318851341573340964250173287103925645369719468533203962041593450342885 : Int) * 733053756291 + (1 : Int) * 291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336) * (291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336 : Int) = (-118172970046001433635653431289440523421785479062416791516319383449988837942852069127285869422656414957018967203722993604777442348027481379928502968226162316028389 : Int) * 291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336 * 733053756291 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P08LogY) * q11EdgeS002G019082P08LogP6) / ((1 : Rat) - (q11EdgeS002G019082P08LogY ^ 2))))) + ((q11EdgeS002G019082P08LogUp - q11EdgeS002G019082P08LogDown) / q11EdgeS002G019082P08LogDown)) = N3.frac (-118172970046001433635653431289440523421785479062416791516319383449988837942852069127285869422656414957018967203722993604777442348027481379928502968226162316028389) (291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G019082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (138995897836136090085672833016767423014417345675515720758055901575234441462908083590187823309141664165313897385465949509143394386543343809748913273273581568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-118172970046001433635653431289440523421785479062416791516319383449988837942852069127285869422656414957018967203722993604777442348027481379928502968226162316028389 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336) * (138995897836136090085672833016767423014417345675515720758055901575234441462908083590187823309141664165313897385465949509143394386543343809748913273273581568000000000000000000000 : Int) = (39995351481357596541453391376514830761456734118177828875703168744466920882904285906365080062532413823216922834924271859874876440948122795355624934590857894608986982337093091799 : Int) * 291495525138848473595348953106779834709531365318099144819198450100306059382820613317329574028413059287616370529724686944999087824528146557302552968872238132494336 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P08LogY) * q11EdgeS002G019082P08LogP6) / ((1 : Rat) - (q11EdgeS002G019082P08LogY ^ 2))))) + ((q11EdgeS002G019082P08LogUp - q11EdgeS002G019082P08LogDown) / q11EdgeS002G019082P08LogDown)) + ((q11EdgeS002G019082P08LogK : Rat) * L2.hi)) = N3.frac (39995351481357596541453391376514830761456734118177828875703168744466920882904285906365080062532413823216922834924271859874876440948122795355624934590857894608986982337093091799) (138995897836136090085672833016767423014417345675515720758055901575234441462908083590187823309141664165313897385465949509143394386543343809748913273273581568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (138995897836136090085672833016767423014417345675515720758055901575234441462908083590187823309141664165313897385465949509143394386543343809748913273273581568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (316378786529 : Int) * 138995897836136090085672833016767423014417345675515720758055901575234441462908083590187823309141664165313897385465949509143394386543343809748913273273581568000000000000000000000 ≤ (39995351007662756628449910229541358372167878630655034523901862605476166925425075864100669720629908987537845406737674416088896106309944190790971529823681849684466226107276541481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2166322390495869817569142176682750343533382808271990705672599025275314337095857123445457780813994372642328107042175097141600601891194146152256902572914776907298121953895776256 rfl
  have hInt115 : (39995351007662756628449910229541358372167878630655034523901862605476166925425075864100669720629908987537845406737674416088896106309944190790971529823681849684466226107276541481 : Int) * 1099511627776 < ((316378786529 : Int)+1) * 138995897836136090085672833016767423014417345675515720758055901575234441462908083590187823309141664165313897385465949509143394386543343809748913273273581568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136829575445640220268103690840084672670883962867243730052383302549959127125812226466742365528327669792671569278423774412001793784652149663596656370700666791092701878046104223743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P08LogY) * q11EdgeS002G019082P08LogP6) / ((1 : Rat) - (q11EdgeS002G019082P08LogY ^ 2))))) + ((q11EdgeS002G019082P08LogK : Rat) * L2.lo))) = N3.frac (316378786529) 1099511627776 := root129_rdn_cert (316378786529 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (138995897836136090085672833016767423014417345675515720758055901575234441462908083590187823309141664165313897385465949509143394386543343809748913273273581568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((316378790277 : Int)-1) * 138995897836136090085672833016767423014417345675515720758055901575234441462908083590187823309141664165313897385465949509143394386543343809748913273273581568000000000000000000000 < (39995351481357596541453391376514830761456734118177828875703168744466920882904285906365080062532413823216922834924271859874876440948122795355624934590857894608986982337093091799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17521632226758103864793950987130159463956812304019220874834982223303276069254216707703310996212192352854324050093258242791787724680227925792553396176299219851386107963086209023 rfl
  have hInt119 : (39995351481357596541453391376514830761456734118177828875703168744466920882904285906365080062532413823216922834924271859874876440948122795355624934590857894608986982337093091799 : Int) * 1099511627776 ≤ (316378790277 : Int) * 138995897836136090085672833016767423014417345675515720758055901575234441462908083590187823309141664165313897385465949509143394386543343809748913273273581568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121474265609377986220878882029637263550460533371496499883220919351931165393653866882484512312929471812459573335372691266351606661863115883956359877097282348148613892036913790976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P08LogY) * q11EdgeS002G019082P08LogP6) / ((1 : Rat) - (q11EdgeS002G019082P08LogY ^ 2))))) + ((q11EdgeS002G019082P08LogUp - q11EdgeS002G019082P08LogDown) / q11EdgeS002G019082P08LogDown)) + ((q11EdgeS002G019082P08LogK : Rat) * L2.hi))) = N3.frac (316378790277) 1099511627776 := root129_rup_cert (316378790277 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G019082P08LogPositive.lo = N3.frac (316378786529) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G019082P08LogPositive.hi = N3.frac (316378790277) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (316378786529 : Int) * 1099511627776 = (316378786529 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P08LogY) * q11EdgeS002G019082P08LogP6) / ((1 : Rat) - (q11EdgeS002G019082P08LogY ^ 2))))) + ((q11EdgeS002G019082P08LogK : Rat) * L2.lo))) = q11EdgeS002G019082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (316378790277 : Int) * 1099511627776 = (316378790277 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G019082P08LogY * q11EdgeS002G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P08LogY) * q11EdgeS002G019082P08LogP6) / ((1 : Rat) - (q11EdgeS002G019082P08LogY ^ 2))))) + ((q11EdgeS002G019082P08LogUp - q11EdgeS002G019082P08LogDown) / q11EdgeS002G019082P08LogDown)) + ((q11EdgeS002G019082P08LogK : Rat) * L2.hi))) = q11EdgeS002G019082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G019082P08LogValue : QI := ⟨((316378786529 : Rat) / 1099511627776), ((316378790277 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P08LogValue_exact : logI q11EdgeS002G019082P08LogArgument = q11EdgeS002G019082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082P08LogArgument q11EdgeS002G019082P08LogK q11EdgeS002G019082P08LogPositive q11EdgeS002G019082P08LogValue q11EdgeS002G019082P08LogK_exact q11EdgeS002G019082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P08LogArgument = N3.frac (2107898296639928227991189243520375842029841) (1580824508048140089032503051281396025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt7 : (0 : Int) * 1580824508048140089032503051281396025000000 < (2107898296639928227991189243520375842029841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2107898296639928227991189243520375842029840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P08LogPositive.lo = N3.frac (316378786529) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G019082P08LogPositive.hi = N3.frac (316378790277) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082P08LogValue.lo = N3.frac (316378786529) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G019082P08LogValue.hi = N3.frac (316378790277) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316378786529 : Int) * 1099511627776 = (316378786529 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G019082P08LogPositive.lo = q11EdgeS002G019082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316378790277 : Int) * 1099511627776 = (316378790277 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082P08LogPositive.hi = q11EdgeS002G019082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082P08AtanMagnitude : Rat := ((1435266725233709624471 : Rat) / 218878331675000000000)
def q11EdgeS002G019082P08AtanReduced : Rat := ((218878331675000000000 : Rat) / 1435266725233709624471)
def q11EdgeS002G019082P08AtanRatio : Rat := ((-559753398533709624471 : Rat) / 5959945232609838497884)
def q11EdgeS002G019082P08AtanDown : Rat := ((-51632636405 : Rat) / 549755813888)
def q11EdgeS002G019082P08AtanUp : Rat := ((-103265272809 : Rat) / 1099511627776)
def q11EdgeS002G019082P08AtanIndex : Nat := 1
theorem q11EdgeS002G019082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082P08AtanArgument = q11EdgeS002G019082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082P08AtanArgument = N3.frac (1435266725233709624471) (218878331675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (0 : Int) * 218878331675000000000 ≤ (1435266725233709624471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1435266725233709624471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082P08AtanMagnitude = N3.frac (1435266725233709624471) (218878331675000000000) := rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1435266725233709624471 : Int) * 218878331675000000000 = (1435266725233709624471 : Int) * 218878331675000000000 := rfl
  have hBridge11 : q11EdgeS002G019082P08AtanArgument = q11EdgeS002G019082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082P08AtanMagnitude = q11EdgeS002G019082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G019082P08AtanMagnitude = N3.frac (1435266725233709624471) (218878331675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (1 : Int) * 218878331675000000000 < (1435266725233709624471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216388393558709624470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1435266725233709624471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1435266725233709624471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218878331675000000000 * (1435266725233709624471 : Int) = (218878331675000000000 : Int) * 1 * (1435266725233709624471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082P08AtanMagnitude) = N3.frac (218878331675000000000) (1435266725233709624471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082P08AtanReduced = N3.frac (218878331675000000000) (1435266725233709624471) := rfl
  have hInt14 : (1435266725233709624471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1435266725233709624471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218878331675000000000 : Int) * 1435266725233709624471 = (218878331675000000000 : Int) * 1435266725233709624471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082P08AtanMagnitude) = q11EdgeS002G019082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082P08AtanIndex_exact : atIdx q11EdgeS002G019082P08AtanReduced = q11EdgeS002G019082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G019082P08AtanReduced = N3.frac (218878331675000000000) (1435266725233709624471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1435266725233709624471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1435266725233709624470 rfl
  have hInt12 : (1 : Int) * 1435266725233709624471 ≤ (218878331675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315759928166290375529 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G019082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1435266725233709624471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1435266725233709624470 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (218878331675000000000 : Int) * 8 < (3 : Int) * 1435266725233709624471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2554773522301128873412 rfl
  have hBridge25 : q11EdgeS002G019082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G019082P08AtanIndex]
theorem q11EdgeS002G019082P08AtanRatio_exact : (q11EdgeS002G019082P08AtanReduced - (q11EdgeS002G019082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082P08AtanReduced * ((q11EdgeS002G019082P08AtanIndex : Rat) / 4)) = q11EdgeS002G019082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G019082P08AtanReduced = N3.frac (218878331675000000000) (1435266725233709624471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G019082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G019082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G019082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1435266725233709624471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5741066900934838497884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218878331675000000000 : Int) * 4 - (1 : Int) * 1435266725233709624471) * (5741066900934838497884 : Int) = (-559753398533709624471 : Int) * 1435266725233709624471 * 4 := rfl
  have hBridge16 : (q11EdgeS002G019082P08AtanReduced - ((q11EdgeS002G019082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-559753398533709624471) (5741066900934838497884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1435266725233709624471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1435266725233709624471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218878331675000000000 : Int) * (1 : Int) * (1435266725233709624471 : Int) = (54719582918750000000 : Int) * 1435266725233709624471 * 4 := rfl
  have hBridge22 : (q11EdgeS002G019082P08AtanReduced * ((q11EdgeS002G019082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (54719582918750000000) (1435266725233709624471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1435266725233709624471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1435266725233709624471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1435266725233709624471 + (54719582918750000000 : Int) * 1) * (1435266725233709624471 : Int) = (1489986308152459624471 : Int) * 1 * 1435266725233709624471 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082P08AtanReduced * ((q11EdgeS002G019082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1489986308152459624471) (1435266725233709624471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5741066900934838497884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1435266725233709624471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5959945232609838497884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1489986308152459624471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-559753398533709624471 : Int) * 1435266725233709624471 * (5959945232609838497884 : Int) = (-559753398533709624471 : Int) * 5741066900934838497884 * (1489986308152459624471 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P08AtanReduced - ((q11EdgeS002G019082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P08AtanReduced * ((q11EdgeS002G019082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-559753398533709624471) (5959945232609838497884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082P08AtanRatio = N3.frac (-559753398533709624471) (5959945232609838497884) := rfl
  have hInt35 : (5959945232609838497884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5959945232609838497884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-559753398533709624471 : Int) * 5959945232609838497884 = (-559753398533709624471 : Int) * 5959945232609838497884 := rfl
  have hBridge38 : ((q11EdgeS002G019082P08AtanReduced - ((q11EdgeS002G019082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P08AtanReduced * ((q11EdgeS002G019082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082P08AtanDown_exact : rdn q11EdgeS002G019082P08AtanRatio = q11EdgeS002G019082P08AtanDown := by
  have hBridge1 : q11EdgeS002G019082P08AtanRatio = N3.frac (-559753398533709624471) (5959945232609838497884) := rfl
  have hInt2 : 0 < (5959945232609838497884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-103265272810 : Int) * 5959945232609838497884 ≤ (-559753398533709624471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3166759964204974827544 rfl
  have hInt4 : (-559753398533709624471 : Int) * 1099511627776 < ((-103265272810 : Int)+1) * 5959945232609838497884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2793185268404863670339 rfl
  have hBridge5 : (rdn q11EdgeS002G019082P08AtanRatio) = N3.frac (-103265272810) 1099511627776 := root129_rdn_cert (-103265272810 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103265272810 : Int) * 549755813888 = (-51632636405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082P08AtanRatio) = q11EdgeS002G019082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082P08AtanUp_exact : rup q11EdgeS002G019082P08AtanRatio = q11EdgeS002G019082P08AtanUp := by
  have hBridge1 : q11EdgeS002G019082P08AtanRatio = N3.frac (-559753398533709624471) (5959945232609838497884) := rfl
  have hInt2 : 0 < (5959945232609838497884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-103265272809 : Int)-1) * 5959945232609838497884 < (-559753398533709624471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3166759964204974827543 rfl
  have hInt4 : (-559753398533709624471 : Int) * 1099511627776 ≤ (-103265272809 : Int) * 5959945232609838497884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2793185268404863670340 rfl
  have hBridge5 : (rup q11EdgeS002G019082P08AtanRatio) = N3.frac (-103265272809) 1099511627776 := root129_rup_cert (-103265272809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P08AtanUp = N3.frac (-103265272809) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103265272809 : Int) * 1099511627776 = (-103265272809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082P08AtanRatio) = q11EdgeS002G019082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082P08AtanH0 : Rat := ((248920929391519337471448265983845066951095161407337495058697843677625835034023405688846122788672197534469477060497376351 : Rat) / (99 * 2 ^ 390))
def q11EdgeS002G019082P08AtanH1 : Rat := ((273893952129738007776706889207447711801110015599394005804909825509298075291176147894935450551913 : Rat) / (99 * 2 ^ 312))
def q11EdgeS002G019082P08AtanH2 : Rat := ((2715988764585637908581617663822272080843528943421442039949182949930534091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G019082P08AtanH3 : Rat := ((8981448104677171816428087117585008178529766189839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G019082P08AtanH4 : Rat := ((3300552641661051848525759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G019082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P08AtanP1 : Rat := ((2665929142130931324025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G019082P08AtanP2 : Rat := ((7107178190862963428654927484710939542200625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G019082P08AtanP3 : Rat := ((18947233457338964583542701002436596452166351256775805193432515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G019082P08AtanP4 : Rat := ((50511981836678145818552549189934164056497803171843701975289569341619434255267750390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G019082P08AtanP5 : Rat := ((134661364405188554073207706083639083694103449237296981238880767296435174401341642843862717483277742197265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G019082P08AtanP6 : Rat := ((358997655686905053045191569031924514366651311502734448287318171164629327821619266602558822419898642549073612985044351015869140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G019082P08AtanH6_exact : hsum (-q11EdgeS002G019082P08AtanDown ^ 2) 6 0 = q11EdgeS002G019082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge8 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (-2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082P08AtanH5_exact : hsum (-q11EdgeS002G019082P08AtanDown ^ 2) 5 1 = q11EdgeS002G019082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge8 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (-2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2665929142130931324025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH6)) = q11EdgeS002G019082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P08AtanDown ^ 2) 5 0 q11EdgeS002G019082P08AtanH6 q11EdgeS002G019082P08AtanH5 q11EdgeS002G019082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a61ce459bdf5f24c : q11EdgeS002G019082P08AtanH4 = N3.frac (3300552641661051848525759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanH4_exact : hsum (-q11EdgeS002G019082P08AtanDown ^ 2) 4 2 = q11EdgeS002G019082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge8 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (-2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P08AtanH4 = N3.frac (3300552641661051848525759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a61ce459bdf5f24c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2665929142130931324025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2665929142130931324025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH5) = N3.frac (-2665929142130931324025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2665929142130931324025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3300552641661051848525759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH5)) = N3.frac (3300552641661051848525759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3300552641661051848525759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3300552641661051848525759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH5)) = q11EdgeS002G019082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P08AtanDown ^ 2) 4 1 q11EdgeS002G019082P08AtanH5 q11EdgeS002G019082P08AtanH4 q11EdgeS002G019082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2328da193ddfc40e : q11EdgeS002G019082P08AtanH3 = N3.frac (8981448104677171816428087117585008178529766189839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanH3_exact : hsum (-q11EdgeS002G019082P08AtanDown ^ 2) 3 3 = q11EdgeS002G019082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge8 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (-2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P08AtanH3 = N3.frac (8981448104677171816428087117585008178529766189839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2328da193ddfc40e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P08AtanH4 = N3.frac (3300552641661051848525759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a61ce459bdf5f24c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2665929142130931324025 : Int) * (3300552641661051848525759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8799039472541427136744683549570429370188059975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH4) = N3.frac (-8799039472541427136744683549570429370188059975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8799039472541427136744683549570429370188059975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8981448104677171816428087117585008178529766189839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH4)) = N3.frac (8981448104677171816428087117585008178529766189839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8981448104677171816428087117585008178529766189839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8981448104677171816428087117585008178529766189839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH4)) = q11EdgeS002G019082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P08AtanDown ^ 2) 3 2 q11EdgeS002G019082P08AtanH4 q11EdgeS002G019082P08AtanH3 q11EdgeS002G019082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_86e13e764ae4de81 : q11EdgeS002G019082P08AtanH2 = N3.frac (2715988764585637908581617663822272080843528943421442039949182949930534091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanH2_exact : hsum (-q11EdgeS002G019082P08AtanDown ^ 2) 2 4 = q11EdgeS002G019082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge8 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (-2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P08AtanH2 = N3.frac (2715988764585637908581617663822272080843528943421442039949182949930534091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_86e13e764ae4de81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P08AtanH3 = N3.frac (8981448104677171816428087117585008178529766189839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2328da193ddfc40e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2665929142130931324025 : Int) * (8981448104677171816428087117585008178529766189839 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-3420557748685070248509131527885999665422041911606207179035328538797425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH3) = N3.frac (-3420557748685070248509131527885999665422041911606207179035328538797425) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-3420557748685070248509131527885999665422041911606207179035328538797425 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2715988764585637908581617663822272080843528943421442039949182949930534091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH3)) = N3.frac (2715988764585637908581617663822272080843528943421442039949182949930534091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2715988764585637908581617663822272080843528943421442039949182949930534091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2715988764585637908581617663822272080843528943421442039949182949930534091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH3)) = q11EdgeS002G019082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P08AtanDown ^ 2) 2 3 q11EdgeS002G019082P08AtanH3 q11EdgeS002G019082P08AtanH2 q11EdgeS002G019082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8c86c8eb3e3052eb : q11EdgeS002G019082P08AtanH1 = N3.frac (273893952129738007776706889207447711801110015599394005804909825509298075291176147894935450551913) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanH1_exact : hsum (-q11EdgeS002G019082P08AtanDown ^ 2) 1 5 = q11EdgeS002G019082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge8 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (-2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P08AtanH1 = N3.frac (273893952129738007776706889207447711801110015599394005804909825509298075291176147894935450551913) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8c86c8eb3e3052eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P08AtanH2 = N3.frac (2715988764585637908581617663822272080843528943421442039949182949930534091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_86e13e764ae4de81
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2665929142130931324025 : Int) * (2715988764585637908581617663822272080843528943421442039949182949930534091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-1448126719441807532026377603471115471894864235643265321076006749034936235234548006462005967255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH2) = N3.frac (-1448126719441807532026377603471115471894864235643265321076006749034936235234548006462005967255) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-1448126719441807532026377603471115471894864235643265321076006749034936235234548006462005967255 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (273893952129738007776706889207447711801110015599394005804909825509298075291176147894935450551913 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH2)) = N3.frac (273893952129738007776706889207447711801110015599394005804909825509298075291176147894935450551913) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (273893952129738007776706889207447711801110015599394005804909825509298075291176147894935450551913 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (273893952129738007776706889207447711801110015599394005804909825509298075291176147894935450551913 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH2)) = q11EdgeS002G019082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P08AtanDown ^ 2) 1 4 q11EdgeS002G019082P08AtanH2 q11EdgeS002G019082P08AtanH1 q11EdgeS002G019082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1218921d0faec18a : q11EdgeS002G019082P08AtanH0 = N3.frac (248920929391519337471448265983845066951095161407337495058697843677625835034023405688846122788672197534469477060497376351) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanH0_exact : hsum (-q11EdgeS002G019082P08AtanDown ^ 2) 0 6 = q11EdgeS002G019082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge8 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (-2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P08AtanH0 = N3.frac (248920929391519337471448265983845066951095161407337495058697843677625835034023405688846122788672197534469477060497376351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1218921d0faec18a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P08AtanH1 = N3.frac (273893952129738007776706889207447711801110015599394005804909825509298075291176147894935450551913) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8c86c8eb3e3052eb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2665929142130931324025 : Int) * (273893952129738007776706889207447711801110015599394005804909825509298075291176147894935450551913 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-730181868836082817551732090664870117890066610331575029422543331675058110182920745074668202278627965681317886086609825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH1) = N3.frac (-730181868836082817551732090664870117890066610331575029422543331675058110182920745074668202278627965681317886086609825) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-730181868836082817551732090664870117890066610331575029422543331675058110182920745074668202278627965681317886086609825 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (248920929391519337471448265983845066951095161407337495058697843677625835034023405688846122788672197534469477060497376351 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH1)) = N3.frac (248920929391519337471448265983845066951095161407337495058697843677625835034023405688846122788672197534469477060497376351) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (248920929391519337471448265983845066951095161407337495058697843677625835034023405688846122788672197534469477060497376351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (248920929391519337471448265983845066951095161407337495058697843677625835034023405688846122788672197534469477060497376351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P08AtanDown ^ 2)) * q11EdgeS002G019082P08AtanH1)) = q11EdgeS002G019082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P08AtanDown ^ 2) 0 5 q11EdgeS002G019082P08AtanH1 q11EdgeS002G019082P08AtanH0 q11EdgeS002G019082P08AtanH1_exact hBridge33
theorem q11EdgeS002G019082P08AtanP0_exact : (q11EdgeS002G019082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G019082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_96ac09fd3278ed82 : q11EdgeS002G019082P08AtanP1 = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanP1_exact : (q11EdgeS002G019082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G019082P08AtanP1 = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_96ac09fd3278ed82
  have hBridge2 : q11EdgeS002G019082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge10 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2665929142130931324025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P08AtanP0 * (q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2665929142130931324025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2665929142130931324025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P08AtanP0 * (q11EdgeS002G019082P08AtanDown ^ 2)) = q11EdgeS002G019082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P08AtanDown ^ 2) 0 q11EdgeS002G019082P08AtanP0 q11EdgeS002G019082P08AtanP1 q11EdgeS002G019082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9785bc2bd521d5f8 : q11EdgeS002G019082P08AtanP2 = N3.frac (7107178190862963428654927484710939542200625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanP2_exact : (q11EdgeS002G019082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G019082P08AtanP2 = N3.frac (7107178190862963428654927484710939542200625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9785bc2bd521d5f8
  have hBridge2 : q11EdgeS002G019082P08AtanP1 = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_96ac09fd3278ed82
  have hBridge3 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge10 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2665929142130931324025 : Int) * (2665929142130931324025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7107178190862963428654927484710939542200625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P08AtanP1 * (q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (7107178190862963428654927484710939542200625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7107178190862963428654927484710939542200625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7107178190862963428654927484710939542200625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P08AtanP1 * (q11EdgeS002G019082P08AtanDown ^ 2)) = q11EdgeS002G019082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P08AtanDown ^ 2) 1 q11EdgeS002G019082P08AtanP1 q11EdgeS002G019082P08AtanP2 q11EdgeS002G019082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4bf1a926a9688cf8 : q11EdgeS002G019082P08AtanP3 = N3.frac (18947233457338964583542701002436596452166351256775805193432515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanP3_exact : (q11EdgeS002G019082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G019082P08AtanP3 = N3.frac (18947233457338964583542701002436596452166351256775805193432515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4bf1a926a9688cf8
  have hBridge2 : q11EdgeS002G019082P08AtanP2 = N3.frac (7107178190862963428654927484710939542200625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9785bc2bd521d5f8
  have hBridge3 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge10 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7107178190862963428654927484710939542200625 : Int) * (2665929142130931324025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (18947233457338964583542701002436596452166351256775805193432515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P08AtanP2 * (q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (18947233457338964583542701002436596452166351256775805193432515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18947233457338964583542701002436596452166351256775805193432515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (18947233457338964583542701002436596452166351256775805193432515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P08AtanP2 * (q11EdgeS002G019082P08AtanDown ^ 2)) = q11EdgeS002G019082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P08AtanDown ^ 2) 2 q11EdgeS002G019082P08AtanP2 q11EdgeS002G019082P08AtanP3 q11EdgeS002G019082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cf7128ab1a2f85a0 : q11EdgeS002G019082P08AtanP4 = N3.frac (50511981836678145818552549189934164056497803171843701975289569341619434255267750390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanP4_exact : (q11EdgeS002G019082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G019082P08AtanP4 = N3.frac (50511981836678145818552549189934164056497803171843701975289569341619434255267750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cf7128ab1a2f85a0
  have hBridge2 : q11EdgeS002G019082P08AtanP3 = N3.frac (18947233457338964583542701002436596452166351256775805193432515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4bf1a926a9688cf8
  have hBridge3 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge10 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18947233457338964583542701002436596452166351256775805193432515625 : Int) * (2665929142130931324025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (50511981836678145818552549189934164056497803171843701975289569341619434255267750390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P08AtanP3 * (q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (50511981836678145818552549189934164056497803171843701975289569341619434255267750390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50511981836678145818552549189934164056497803171843701975289569341619434255267750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (50511981836678145818552549189934164056497803171843701975289569341619434255267750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P08AtanP3 * (q11EdgeS002G019082P08AtanDown ^ 2)) = q11EdgeS002G019082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P08AtanDown ^ 2) 3 q11EdgeS002G019082P08AtanP3 q11EdgeS002G019082P08AtanP4 q11EdgeS002G019082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_29776f34fcdd393f : q11EdgeS002G019082P08AtanP5 = N3.frac (134661364405188554073207706083639083694103449237296981238880767296435174401341642843862717483277742197265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanP5_exact : (q11EdgeS002G019082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G019082P08AtanP5 = N3.frac (134661364405188554073207706083639083694103449237296981238880767296435174401341642843862717483277742197265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29776f34fcdd393f
  have hBridge2 : q11EdgeS002G019082P08AtanP4 = N3.frac (50511981836678145818552549189934164056497803171843701975289569341619434255267750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cf7128ab1a2f85a0
  have hBridge3 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge10 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50511981836678145818552549189934164056497803171843701975289569341619434255267750390625 : Int) * (2665929142130931324025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (134661364405188554073207706083639083694103449237296981238880767296435174401341642843862717483277742197265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P08AtanP4 * (q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (134661364405188554073207706083639083694103449237296981238880767296435174401341642843862717483277742197265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134661364405188554073207706083639083694103449237296981238880767296435174401341642843862717483277742197265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (134661364405188554073207706083639083694103449237296981238880767296435174401341642843862717483277742197265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P08AtanP4 * (q11EdgeS002G019082P08AtanDown ^ 2)) = q11EdgeS002G019082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P08AtanDown ^ 2) 4 q11EdgeS002G019082P08AtanP4 q11EdgeS002G019082P08AtanP5 q11EdgeS002G019082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7f023869e87e007d : q11EdgeS002G019082P08AtanP6 = N3.frac (358997655686905053045191569031924514366651311502734448287318171164629327821619266602558822419898642549073612985044351015869140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanP6_exact : (q11EdgeS002G019082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G019082P08AtanP6 = N3.frac (358997655686905053045191569031924514366651311502734448287318171164629327821619266602558822419898642549073612985044351015869140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7f023869e87e007d
  have hBridge2 : q11EdgeS002G019082P08AtanP5 = N3.frac (134661364405188554073207706083639083694103449237296981238880767296435174401341642843862717483277742197265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29776f34fcdd393f
  have hBridge3 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51632636405 : Int) * (-51632636405 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2665929142130931324025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P08AtanDown ^ 2) = (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanDown) := pow_two q11EdgeS002G019082P08AtanDown
  have hBridge10 : (q11EdgeS002G019082P08AtanDown ^ 2) = N3.frac (2665929142130931324025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134661364405188554073207706083639083694103449237296981238880767296435174401341642843862717483277742197265625 : Int) * (2665929142130931324025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (358997655686905053045191569031924514366651311502734448287318171164629327821619266602558822419898642549073612985044351015869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P08AtanP5 * (q11EdgeS002G019082P08AtanDown ^ 2)) = N3.frac (358997655686905053045191569031924514366651311502734448287318171164629327821619266602558822419898642549073612985044351015869140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358997655686905053045191569031924514366651311502734448287318171164629327821619266602558822419898642549073612985044351015869140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (358997655686905053045191569031924514366651311502734448287318171164629327821619266602558822419898642549073612985044351015869140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P08AtanP5 * (q11EdgeS002G019082P08AtanDown ^ 2)) = q11EdgeS002G019082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P08AtanDown ^ 2) 5 q11EdgeS002G019082P08AtanP5 q11EdgeS002G019082P08AtanP6 q11EdgeS002G019082P08AtanP5_exact hBridge19
def q11EdgeS002G019082P08AtanSeries : QI := ⟨((-50497366414207993164287108938529431938330233783982800143680362822235821850338472944314434576630997040998073954205345284756254202018168166954126218637471535 : Rat) / (1287 * 2 ^ 507)), ((-50497366413713882316458237475231550460376077076235466768244177909413282441789522490473198801072640447513741955413954782056729451245076792212562595201290449 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS002G019082P08AtanShifted : QI := ⟨((38912878130650114433798648759656772320358414139235958652815751156415676742563929451902940632290248469853308725068548921918014571802232905941357143768379047221104584009221 : Rat) / (613689422607421875 * 2 ^ 507)), ((38912878130885724846828968933713130243938174854501478807442266736123985940404424288457756482418135017147368842146467354708933727097589106377526029659753176621389473536507 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G019082P08AtanPositive : QI := ⟨((364989412927646936459898302060033355123832347151844896713759294485147937088765177633427810406879565727249199691577254297255163919730886329711755708248571044630788953712133 : Rat) / (613689422607421875 * 2 ^ 507)), ((364989412927882546874214283157051851287984304870228434479745312723931388005375507672234739353922984547533606674140841263448546198339282633721185888443703261451616389323259 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G019082P08AtanValue : QI := ⟨((780357589551 : Rat) / 549755813888), ((48772349347 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_6535751827c04202 : q11EdgeS002G019082P08AtanSeries.lo = N3.frac (-50497366414207993164287108938529431938330233783982800143680362822235821850338472944314434576630997040998073954205345284756254202018168166954126218637471535) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcfc84bd4c147861 : q11EdgeS002G019082P08AtanSeries.hi = N3.frac (-50497366413713882316458237475231550460376077076235466768244177909413282441789522490473198801072640447513741955413954782056729451245076792212562595201290449) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanSeries_exact : atser q11EdgeS002G019082P08AtanRatio = q11EdgeS002G019082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082P08AtanRatio q11EdgeS002G019082P08AtanDown q11EdgeS002G019082P08AtanUp q11EdgeS002G019082P08AtanH0 q11EdgeS002G019082P08AtanP6 q11EdgeS002G019082P08AtanSeries
    q11EdgeS002G019082P08AtanDown_exact q11EdgeS002G019082P08AtanUp_exact q11EdgeS002G019082P08AtanH0_exact q11EdgeS002G019082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P08AtanDown = N3.frac (-51632636405) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G019082P08AtanUp = N3.frac (-103265272809) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G019082P08AtanH0 = N3.frac (248920929391519337471448265983845066951095161407337495058697843677625835034023405688846122788672197534469477060497376351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1218921d0faec18a
  have hBridge7 : q11EdgeS002G019082P08AtanP6 = N3.frac (358997655686905053045191569031924514366651311502734448287318171164629327821619266602558822419898642549073612985044351015869140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7f023869e87e007d
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-51632636405 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51632636404 rfl
  have hBridge11 : q11EdgeS002G019082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-51632636405 : Int) * (248920929391519337471448265983845066951095161407337495058697843677625835034023405688846122788672197534469477060497376351 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (-12852443840866995842189780386311601945738778385499844981489229895364382773946241310192000421941496228029599963635149221587628658155 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanH0) = N3.frac (-12852443840866995842189780386311601945738778385499844981489229895364382773946241310192000421941496228029599963635149221587628658155) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G019082P08AtanDown) = N3.frac (51632636405) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-51632636405) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (51632636405 : Int) * (358997655686905053045191569031924514366651311502734448287318171164629327821619266602558822419898642549073612985044351015869140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (18535995426329349123639614317396816287699506024237081931687374104292861480013218290832679320631588847689380228836481678801563722950439453125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G019082P08AtanDown) * q11EdgeS002G019082P08AtanP6) = N3.frac (18535995426329349123639614317396816287699506024237081931687374104292861480013218290832679320631588847689380228836481678801563722950439453125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18535995426329349123639614317396816287699506024237081931687374104292861480013218290832679320631588847689380228836481678801563722950439453125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (18535995426329349123639614317396816287699506024237081931687374104292861480013218290832679320631588847689380228836481678801563722950439453125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G019082P08AtanDown) * q11EdgeS002G019082P08AtanP6) / (13 : Rat)) = N3.frac (18535995426329349123639614317396816287699506024237081931687374104292861480013218290832679320631588847689380228836481678801563722950439453125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-12852443840866995842189780386311601945738778385499844981489229895364382773946241310192000421941496228029599963635149221587628658155 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (18535995426329349123639614317396816287699506024237081931687374104292861480013218290832679320631588847689380228836481678801563722950439453125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-50497366414207993164287108938529431938330233783982800143680362822235821850338472944314434576630997040998073954205345284756254202018168166954126218637471535 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanH0) - (((-q11EdgeS002G019082P08AtanDown) * q11EdgeS002G019082P08AtanP6) / (13 : Rat))) = N3.frac (-50497366414207993164287108938529431938330233783982800143680362822235821850338472944314434576630997040998073954205345284756254202018168166954126218637471535) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-12852443840866995842189780386311601945738778385499844981489229895364382773946241310192000421941496228029599963635149221587628658155 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (18535995426329349123639614317396816287699506024237081931687374104292861480013218290832679320631588847689380228836481678801563722950439453125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-50497366414204323037192695727402951294695389214357835641487563880013347750265822957741391959409412170492588899613502787470944578645765457336982031625752785 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanH0) + (((-q11EdgeS002G019082P08AtanDown) * q11EdgeS002G019082P08AtanP6) / (13 : Rat))) = N3.frac (-50497366414204323037192695727402951294695389214357835641487563880013347750265822957741391959409412170492588899613502787470944578645765457336982031625752785) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-103265272809 : Int) * 549755813888 - (-51632636405 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G019082P08AtanUp - q11EdgeS002G019082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-50497366414204323037192695727402951294695389214357835641487563880013347750265822957741391959409412170492588899613502787470944578645765457336982031625752785 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-50497366413713882316458237475231550460376077076235466768244177909413282441789522490473198801072640447513741955413954782056729451245076792212562595201290449 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanH0) + (((-q11EdgeS002G019082P08AtanDown) * q11EdgeS002G019082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P08AtanUp - q11EdgeS002G019082P08AtanDown)) = N3.frac (-50497366413713882316458237475231550460376077076235466768244177909413282441789522490473198801072640447513741955413954782056729451245076792212562595201290449) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G019082P08AtanSeries.lo = N3.frac (-50497366414207993164287108938529431938330233783982800143680362822235821850338472944314434576630997040998073954205345284756254202018168166954126218637471535) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6535751827c04202
  have hBridge53 : q11EdgeS002G019082P08AtanSeries.hi = N3.frac (-50497366413713882316458237475231550460376077076235466768244177909413282441789522490473198801072640447513741955413954782056729451245076792212562595201290449) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fcfc84bd4c147861
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-50497366414207993164287108938529431938330233783982800143680362822235821850338472944314434576630997040998073954205345284756254202018168166954126218637471535 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-50497366414207993164287108938529431938330233783982800143680362822235821850338472944314434576630997040998073954205345284756254202018168166954126218637471535 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanH0) - (((-q11EdgeS002G019082P08AtanDown) * q11EdgeS002G019082P08AtanP6) / (13 : Rat))) = q11EdgeS002G019082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-50497366413713882316458237475231550460376077076235466768244177909413282441789522490473198801072640447513741955413954782056729451245076792212562595201290449 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-50497366413713882316458237475231550460376077076235466768244177909413282441789522490473198801072640447513741955413954782056729451245076792212562595201290449 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G019082P08AtanDown * q11EdgeS002G019082P08AtanH0) + (((-q11EdgeS002G019082P08AtanDown) * q11EdgeS002G019082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P08AtanUp - q11EdgeS002G019082P08AtanDown)) = q11EdgeS002G019082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c717cc75d3d740b5 : q11EdgeS002G019082P08AtanShifted.lo = N3.frac (38912878130650114433798648759656772320358414139235958652815751156415676742563929451902940632290248469853308725068548921918014571802232905941357143768379047221104584009221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b977f45b06850c6d : q11EdgeS002G019082P08AtanShifted.hi = N3.frac (38912878130885724846828968933713130243938174854501478807442266736123985940404424288457756482418135017147368842146467354708933727097589106377526029659753176621389473536507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanShifted_exact : atanS q11EdgeS002G019082P08AtanReduced = q11EdgeS002G019082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082P08AtanReduced q11EdgeS002G019082P08AtanRatio q11EdgeS002G019082P08AtanIndex q11EdgeS002G019082P08AtanSeries q11EdgeS002G019082P08AtanShifted
    q11EdgeS002G019082P08AtanIndex_exact q11EdgeS002G019082P08AtanRatio_exact q11EdgeS002G019082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G019082P08AtanSeries.lo = N3.frac (-50497366414207993164287108938529431938330233783982800143680362822235821850338472944314434576630997040998073954205345284756254202018168166954126218637471535) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6535751827c04202
  have hBridge9 : q11EdgeS002G019082P08AtanSeries.hi = N3.frac (-50497366413713882316458237475231550460376077076235466768244177909413282441789522490473198801072640447513741955413954782056729451245076792212562595201290449) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fcfc84bd4c147861
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-50497366414207993164287108938529431938330233783982800143680362822235821850338472944314434576630997040998073954205345284756254202018168166954126218637471535 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (38912878130650114433798648759656772320358414139235958652815751156415676742563929451902940632290248469853308725068548921918014571802232905941357143768379047221104584009221 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G019082P08AtanSeries.lo) = N3.frac (38912878130650114433798648759656772320358414139235958652815751156415676742563929451902940632290248469853308725068548921918014571802232905941357143768379047221104584009221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-50497366413713882316458237475231550460376077076235466768244177909413282441789522490473198801072640447513741955413954782056729451245076792212562595201290449 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (38912878130885724846828968933713130243938174854501478807442266736123985940404424288457756482418135017147368842146467354708933727097589106377526029659753176621389473536507 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G019082P08AtanSeries.hi) = N3.frac (38912878130885724846828968933713130243938174854501478807442266736123985940404424288457756482418135017147368842146467354708933727097589106377526029659753176621389473536507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G019082P08AtanShifted.lo = N3.frac (38912878130650114433798648759656772320358414139235958652815751156415676742563929451902940632290248469853308725068548921918014571802232905941357143768379047221104584009221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c717cc75d3d740b5
  have hBridge21 : q11EdgeS002G019082P08AtanShifted.hi = N3.frac (38912878130885724846828968933713130243938174854501478807442266736123985940404424288457756482418135017147368842146467354708933727097589106377526029659753176621389473536507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b977f45b06850c6d
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (38912878130650114433798648759656772320358414139235958652815751156415676742563929451902940632290248469853308725068548921918014571802232905941357143768379047221104584009221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (38912878130650114433798648759656772320358414139235958652815751156415676742563929451902940632290248469853308725068548921918014571802232905941357143768379047221104584009221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G019082P08AtanSeries.lo) = q11EdgeS002G019082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (38912878130885724846828968933713130243938174854501478807442266736123985940404424288457756482418135017147368842146467354708933727097589106377526029659753176621389473536507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (38912878130885724846828968933713130243938174854501478807442266736123985940404424288457756482418135017147368842146467354708933727097589106377526029659753176621389473536507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G019082P08AtanSeries.hi) = q11EdgeS002G019082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G019082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_00947458e4bfccd2 : q11EdgeS002G019082P08AtanPositive.lo = N3.frac (364989412927646936459898302060033355123832347151844896713759294485147937088765177633427810406879565727249199691577254297255163919730886329711755708248571044630788953712133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f916840f1cab125 : q11EdgeS002G019082P08AtanPositive.hi = N3.frac (364989412927882546874214283157051851287984304870228434479745312723931388005375507672234739353922984547533606674140841263448546198339282633721185888443703261451616389323259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P08AtanPositive_exact : atanP q11EdgeS002G019082P08AtanMagnitude = q11EdgeS002G019082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082P08AtanMagnitude q11EdgeS002G019082P08AtanReduced q11EdgeS002G019082P08AtanShifted q11EdgeS002G019082P08AtanPositive
    q11EdgeS002G019082P08AtanReduced_exact q11EdgeS002G019082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P08AtanMagnitude = N3.frac (1435266725233709624471) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (1 : Int) * 218878331675000000000 < (1435266725233709624471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216388393558709624470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082P08AtanShifted.lo = N3.frac (38912878130650114433798648759656772320358414139235958652815751156415676742563929451902940632290248469853308725068548921918014571802232905941357143768379047221104584009221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c717cc75d3d740b5
  have hBridge24 : q11EdgeS002G019082P08AtanShifted.hi = N3.frac (38912878130885724846828968933713130243938174854501478807442266736123985940404424288457756482418135017147368842146467354708933727097589106377526029659753176621389473536507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b977f45b06850c6d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (38912878130885724846828968933713130243938174854501478807442266736123985940404424288457756482418135017147368842146467354708933727097589106377526029659753176621389473536507 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (364989412927646936459898302060033355123832347151844896713759294485147937088765177633427810406879565727249199691577254297255163919730886329711755708248571044630788953712133 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P08AtanShifted.hi) = N3.frac (364989412927646936459898302060033355123832347151844896713759294485147937088765177633427810406879565727249199691577254297255163919730886329711755708248571044630788953712133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (38912878130650114433798648759656772320358414139235958652815751156415676742563929451902940632290248469853308725068548921918014571802232905941357143768379047221104584009221 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (364989412927882546874214283157051851287984304870228434479745312723931388005375507672234739353922984547533606674140841263448546198339282633721185888443703261451616389323259 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P08AtanShifted.lo) = N3.frac (364989412927882546874214283157051851287984304870228434479745312723931388005375507672234739353922984547533606674140841263448546198339282633721185888443703261451616389323259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082P08AtanPositive.lo = N3.frac (364989412927646936459898302060033355123832347151844896713759294485147937088765177633427810406879565727249199691577254297255163919730886329711755708248571044630788953712133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00947458e4bfccd2
  have hBridge46 : q11EdgeS002G019082P08AtanPositive.hi = N3.frac (364989412927882546874214283157051851287984304870228434479745312723931388005375507672234739353922984547533606674140841263448546198339282633721185888443703261451616389323259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f916840f1cab125
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (364989412927646936459898302060033355123832347151844896713759294485147937088765177633427810406879565727249199691577254297255163919730886329711755708248571044630788953712133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (364989412927646936459898302060033355123832347151844896713759294485147937088765177633427810406879565727249199691577254297255163919730886329711755708248571044630788953712133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P08AtanShifted.hi) = q11EdgeS002G019082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (364989412927882546874214283157051851287984304870228434479745312723931388005375507672234739353922984547533606674140841263448546198339282633721185888443703261451616389323259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (364989412927882546874214283157051851287984304870228434479745312723931388005375507672234739353922984547533606674140841263448546198339282633721185888443703261451616389323259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P08AtanShifted.lo) = q11EdgeS002G019082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082P08AtanValue_exact : atanI q11EdgeS002G019082P08AtanArgument = q11EdgeS002G019082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082P08AtanArgument q11EdgeS002G019082P08AtanMagnitude q11EdgeS002G019082P08AtanPositive q11EdgeS002G019082P08AtanValue
    q11EdgeS002G019082P08AtanMagnitude_exact q11EdgeS002G019082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P08AtanArgument = N3.frac (1435266725233709624471) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (0 : Int) * 218878331675000000000 ≤ (1435266725233709624471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1435266725233709624471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P08AtanPositive.lo = N3.frac (364989412927646936459898302060033355123832347151844896713759294485147937088765177633427810406879565727249199691577254297255163919730886329711755708248571044630788953712133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00947458e4bfccd2
  have hBridge10 : q11EdgeS002G019082P08AtanPositive.hi = N3.frac (364989412927882546874214283157051851287984304870228434479745312723931388005375507672234739353922984547533606674140841263448546198339282633721185888443703261451616389323259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f916840f1cab125
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1560715179102 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (364989412927646936459898302060033355123832347151844896713759294485147937088765177633427810406879565727249199691577254297255163919730886329711755708248571044630788953712133 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24459120538503308852906613832289614626689170044982456028131002539676020397926194341770716873568201787044657141490026698184272197992150608959237725643507423147272551006208 rfl
  have hInt13 : (364989412927646936459898302060033355123832347151844896713759294485147937088765177633427810406879565727249199691577254297255163919730886329711755708248571044630788953712133 : Int) * 1099511627776 < ((1560715179102 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 232673064053924339261532786791313907645211361770045887725836037910746598985180260256298656223565504893447967521117994016467986662759466875149271491124492576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS002G019082P08AtanPositive.lo) = N3.frac (1560715179102) 1099511627776 := root129_rdn_cert (1560715179102 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1560715179104 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (364989412927882546874214283157051851287984304870228434479745312723931388005375507672234739353922984547533606674140841263448546198339282633721185888443703261451616389323259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26383326111617810331720111035017221911799246790811591655780733382076618280015435294984473415456423775901987103505237535281777619551265805421549537082848891136250147241983 rfl
  have hInt17 : (364989412927882546874214283157051851287984304870228434479745312723931388005375507672234739353922984547533606674140841263448546198339282633721185888443703261451616389323259 : Int) * 1099511627776 ≤ (1560715179104 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 230748858480809837782719289588586300360101285024216752098186307068346001103091019303084899681677282904590637559102783179370481241200351678686959679685151108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS002G019082P08AtanPositive.hi) = N3.frac (1560715179104) 1099511627776 := root129_rup_cert (1560715179104 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082P08AtanValue.lo = N3.frac (780357589551) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G019082P08AtanValue.hi = N3.frac (48772349347) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1560715179102 : Int) * 549755813888 = (780357589551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082P08AtanPositive.lo) = q11EdgeS002G019082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1560715179104 : Int) * 34359738368 = (48772349347 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082P08AtanPositive.hi) = q11EdgeS002G019082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082P08 : EV := ⟨⟨((-50178704955 : Rat) / 68719476736), ((-200714819285 : Rat) / 274877906944)⟩, ⟨((316378786529 : Rat) / 2199023255552), ((316378790277 : Rat) / 2199023255552)⟩, ⟨((780357589551 : Rat) / 549755813888), ((48772349347 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G019082P08AtU_exact : edge q11EdgeS002G019082P08U q11EdgeS002G019082Y = q11EdgeS002G019082P08 := by
  refine q11Edge082_exact q11EdgeS002G019082P08U q11EdgeS002G019082Y q11EdgeS002G019082P08LogArgument q11EdgeS002G019082P08AtanArgument q11EdgeS002G019082P08LogValue q11EdgeS002G019082P08AtanValue q11EdgeS002G019082P08
    q11EdgeS002G019082P08LogArgument_exact q11EdgeS002G019082P08AtanArgument_exact q11EdgeS002G019082P08LogValue_exact q11EdgeS002G019082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P08U = N3.frac (1435266725233709624471) (1257308437913362645000) := rfl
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
  have hInt18 : (0 : Int) * 1257308437913362645000 ≤ (1435266725233709624471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1435266725233709624471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082P08LogValue.lo = N3.frac (316378786529) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G019082P08LogValue.hi = N3.frac (316378790277) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316378786529 : Int) * (2199023255552 : Int) = (316378786529 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.lo) = N3.frac (316378786529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (316378790277 : Int) * (2199023255552 : Int) = (316378790277 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.hi) = N3.frac (316378790277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082P08AtanValue.lo = N3.frac (780357589551) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G019082P08AtanValue.hi = N3.frac (48772349347) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316378786529 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882644469023 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1882644469023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1435266725233709624471 : Int) * (-1882644469023 : Int) * (2764850494373242389331485655040000 : Int) = (-2702096961833997291542770522261833 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2702096961833997291542770522261833) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (780357589551 : Int) * (2160039448729095616665223168 : Int) = (533760522846397788524765625 : Int) * 251461687582672529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082P08AtanValue.lo) = N3.frac (533760522846397788524765625) (2160039448729095616665223168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2702096961833997291542770522261833 : Int) * 2160039448729095616665223168 + (533760522846397788524765625 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (-2018883492590608122231070522261833 : Int) * 2764850494373242389331485655040000 * 2160039448729095616665223168 := rfl
  have hBridge57 : ((q11EdgeS002G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P08AtanValue.lo)) = N3.frac (-2018883492590608122231070522261833) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((316378790277 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882644465275 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1882644465275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110594019774929695573259426201600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1435266725233709624471 : Int) * (-1882644465275 : Int) * (110594019774929695573259426201600 : Int) = (-108083878258184704214673073989781 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.hi) - (1 : Rat))) = N3.frac (-108083878258184704214673073989781) (110594019774929695573259426201600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (135002465545568476041576448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (48772349347 : Int) * (135002465545568476041576448 : Int) = (33360032677942611456953125 : Int) * 251461687582672529 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082P08AtanValue.hi) = N3.frac (33360032677942611456953125) (135002465545568476041576448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110594019774929695573259426201600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (135002465545568476041576448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110594019774929695573259426201600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-108083878258184704214673073989781 : Int) * 135002465545568476041576448 + (33360032677942611456953125 : Int) * 110594019774929695573259426201600) * (110594019774929695573259426201600 : Int) = (-80755339488414116909137073989781 : Int) * 110594019774929695573259426201600 * 135002465545568476041576448 := rfl
  have hBridge77 : ((q11EdgeS002G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P08AtanValue.hi)) = N3.frac (-80755339488414116909137073989781) (110594019774929695573259426201600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-802859279280 : Int) * 2764850494373242389331485655040000 ≤ (-2018883492590608122231070522261833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1057508371410611281914652463726592 rfl
  have hInt80 : (-2018883492590608122231070522261833 : Int) * 1099511627776 < ((-802859279280 : Int)+1) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1707342122962631107416833191313407 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P08AtanValue.lo))) = N3.frac (-802859279280) 1099511627776 := root129_rdn_cert (-802859279280 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110594019774929695573259426201600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-802859277140 : Int)-1) * 110594019774929695573259426201600 < (-80755339488414116909137073989781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107818126499380419467153237868543 rfl
  have hInt84 : (-80755339488414116909137073989781 : Int) * 1099511627776 ≤ (-802859277140 : Int) * 110594019774929695573259426201600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2775893275549276106106188333056 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P08AtanValue.hi))) = N3.frac (-802859277140) 1099511627776 := root129_rup_cert (-802859277140 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082P08.g.lo = N3.frac (-50178704955) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-802859279280 : Int) * 68719476736 = (-50178704955 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P08AtanValue.lo))) = q11EdgeS002G019082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082P08.g.hi = N3.frac (-200714819285) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-802859277140 : Int) * 274877906944 = (-200714819285 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P08AtanValue.hi))) = q11EdgeS002G019082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082P08.l.lo = N3.frac (316378786529) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316378786529 : Int) * 2199023255552 = (316378786529 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.lo) = q11EdgeS002G019082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082P08.l.hi = N3.frac (316378790277) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (316378790277 : Int) * 2199023255552 = (316378790277 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P08LogValue.hi) = q11EdgeS002G019082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082P08.a.lo = N3.frac (780357589551) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (780357589551 : Int) * 549755813888 = (780357589551 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G019082P08AtanValue.lo = q11EdgeS002G019082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082P08.a.hi = N3.frac (48772349347) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (48772349347 : Int) * 34359738368 = (48772349347 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G019082P08AtanValue.hi = q11EdgeS002G019082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082P08_exact : edge (q11EdgeS002G019082X - pinnedEdge 8) q11EdgeS002G019082Y = q11EdgeS002G019082P08 := by
  rw [q11EdgeS002G019082P08U_exact]
  exact q11EdgeS002G019082P08AtU_exact

end Li2Lean.P0.Q11Data
end
