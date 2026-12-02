/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G020.Coordinates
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
def q11EdgeS004G020082P03U : Rat := ((2079915412598448163791 : Rat) / 1439415102427182451250)
def q11EdgeS004G020082P03LogArgument : Rat := ((5567687796862557228412298948528819563491681 : Rat) / 2071915837095456147459742401655958626562500)
def q11EdgeS004G020082P03AtanArgument : Rat := ((693305137532816054597 : Rat) / 371429621462500000000)
theorem q11EdgeS004G020082P03U_exact : q11EdgeS004G020082X - pinnedEdge 3 = q11EdgeS004G020082P03U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1439415102427182451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 32 - (20 : Int) * 5757660409708729805000) * (1439415102427182451250 : Int) = (2079915412598448163791 : Int) * 5757660409708729805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G020082X - pinnedEdge 3) = N3.frac (2079915412598448163791) (1439415102427182451250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082P03U = N3.frac (2079915412598448163791) (1439415102427182451250) := rfl
  have hInt9 : (1439415102427182451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1439415102427182451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2079915412598448163791 : Int) * 1439415102427182451250 = (2079915412598448163791 : Int) * 1439415102427182451250 := rfl
  have hBridge12 : (q11EdgeS004G020082X - pinnedEdge 3) = q11EdgeS004G020082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082P03LogArgument_exact : q11EdgeS004G020082P03U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082P03LogArgument := by
  have hBridge1 : q11EdgeS004G020082P03U = N3.frac (2079915412598448163791) (1439415102427182451250) := rfl
  have hInt2 : (1439415102427182451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1439415102427182451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2071915837095456147459742401655958626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079915412598448163791 : Int) * (2079915412598448163791 : Int) * (2071915837095456147459742401655958626562500 : Int) = (4326048123564572862662142698528819563491681 : Int) * 1439415102427182451250 * 1439415102427182451250 := rfl
  have hBridge6 : (q11EdgeS004G020082P03U * q11EdgeS004G020082P03U) = N3.frac (4326048123564572862662142698528819563491681) (2071915837095456147459742401655958626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03U ^ 2) = (q11EdgeS004G020082P03U * q11EdgeS004G020082P03U) := pow_two q11EdgeS004G020082P03U
  have hBridge8 : (q11EdgeS004G020082P03U ^ 2) = N3.frac (4326048123564572862662142698528819563491681) (2071915837095456147459742401655958626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt10 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891431091510000000 : Int) * (891431091510000000 : Int) * (1326026135741091934374235137059813521 : Int) = (794649390910709994080100000000000000 : Int) * 1151532081941745961 * 1151532081941745961 := rfl
  have hBridge14 : (q11EdgeS004G020082Y * q11EdgeS004G020082Y) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G020082Y ^ 2) = (q11EdgeS004G020082Y * q11EdgeS004G020082Y) := pow_two q11EdgeS004G020082Y
  have hBridge16 : (q11EdgeS004G020082Y ^ 2) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := hBridge15.trans hBridge14
  have hInt17 : (2071915837095456147459742401655958626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2071915837095456147459742401655958626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4326048123564572862662142698528819563491681 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 2071915837095456147459742401655958626562500) * (2071915837095456147459742401655958626562500 : Int) = (5567687796862557228412298948528819563491681 : Int) * 2071915837095456147459742401655958626562500 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082P03U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (5567687796862557228412298948528819563491681) (2071915837095456147459742401655958626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082P03LogArgument = N3.frac (5567687796862557228412298948528819563491681) (2071915837095456147459742401655958626562500) := rfl
  have hInt23 : (2071915837095456147459742401655958626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2071915837095456147459742401655958626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5567687796862557228412298948528819563491681 : Int) * 2071915837095456147459742401655958626562500 = (5567687796862557228412298948528819563491681 : Int) * 2071915837095456147459742401655958626562500 := rfl
  have hBridge26 : ((q11EdgeS004G020082P03U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082P03AtanArgument_exact : q11EdgeS004G020082P03U / q11EdgeS004G020082Y = q11EdgeS004G020082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G020082P03U = N3.frac (2079915412598448163791) (1439415102427182451250) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (1439415102427182451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (371429621462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2079915412598448163791 : Int) * 1151532081941745961 * (371429621462500000000 : Int) = (693305137532816054597 : Int) * 1439415102427182451250 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082P03U / q11EdgeS004G020082Y) = N3.frac (693305137532816054597) (371429621462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082P03AtanArgument = N3.frac (693305137532816054597) (371429621462500000000) := rfl
  have hInt10 : (371429621462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (371429621462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (693305137532816054597 : Int) * 371429621462500000000 = (693305137532816054597 : Int) * 371429621462500000000 := rfl
  have hBridge13 : (q11EdgeS004G020082P03U / q11EdgeS004G020082Y) = q11EdgeS004G020082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082P03LogK : Int := 2
def q11EdgeS004G020082P03LogDown : Rat := ((738656629153 : Rat) / 1099511627776)
def q11EdgeS004G020082P03LogUp : Rat := ((369328314577 : Rat) / 549755813888)
def q11EdgeS004G020082P03LogY : Rat := ((-360854998623 : Rat) / 1838168256929)
theorem q11EdgeS004G020082P03LogK_exact : logRed q11EdgeS004G020082P03LogArgument = q11EdgeS004G020082P03LogK := by
  have hBridge1 : q11EdgeS004G020082P03LogArgument = N3.frac (5567687796862557228412298948528819563491681) (2071915837095456147459742401655958626562500) := rfl
  have hInt2 : (2071915837095456147459742401655958626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-77161233218382207580808921866884919941279 : Int) * 5567687796862557228412298948528819563491681 + (207348990190212858387309894249447904486864 : Int) * 2071915837095456147459742401655958626562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082P03LogArgument.num = (5567687796862557228412298948528819563491681 : Int) ∧ q11EdgeS004G020082P03LogArgument.den = (2071915837095456147459742401655958626562500 : Nat) := N3.canonical hInt2 (-77161233218382207580808921866884919941279) (207348990190212858387309894249447904486864) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5567687796862557228412298948528819563491681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5567687796862557228412298948528819563491681 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5567687796862557228412298948528819563491681 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2071915837095456147459742401655958626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2071915837095456147459742401655958626562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2071915837095456147459742401655958626562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2071915837095456147459742401655958626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4143831674190912294919484803311917253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5567687796862557228412298948528819563491681 : Int) * 1 * (4143831674190912294919484803311917253125000 : Int) = (5567687796862557228412298948528819563491681 : Int) * 2071915837095456147459742401655958626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082P03LogArgument / pow2z (1 : Int)) = N3.frac (5567687796862557228412298948528819563491681) (4143831674190912294919484803311917253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (4143831674190912294919484803311917253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4143831674190912294919484803311917253124999 rfl
  have hInt41 : (4 : Int) * 4143831674190912294919484803311917253125000 < (5567687796862557228412298948528819563491681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127736693824022505558957632338789677975042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G020082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G020082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5567687796862557228412298948528819563491681 : Int) - (Nat.log2 2071915837095456147459742401655958626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G020082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G020082P03LogDown_exact : rdn (q11EdgeS004G020082P03LogArgument / pow2z q11EdgeS004G020082P03LogK) = q11EdgeS004G020082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G020082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P03LogArgument = N3.frac (5567687796862557228412298948528819563491681) (2071915837095456147459742401655958626562500) := rfl
  have hInt10 : (2071915837095456147459742401655958626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5567687796862557228412298948528819563491681 : Int) * 1 * (8287663348381824589838969606623834506250000 : Int) = (5567687796862557228412298948528819563491681 : Int) * 2071915837095456147459742401655958626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P03LogArgument / pow2z q11EdgeS004G020082P03LogK) = N3.frac (5567687796862557228412298948528819563491681) (8287663348381824589838969606623834506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8287663348381824589838969606623834506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (738656629153 : Int) * 8287663348381824589838969606623834506250000 ≤ (5567687796862557228412298948528819563491681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6337875255381748247675621448580847838281456 rfl
  have hInt18 : (5567687796862557228412298948528819563491681 : Int) * 1099511627776 < ((738656629153 : Int)+1) * 8287663348381824589838969606623834506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949788093000076342163348158042986667968543 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082P03LogArgument / pow2z q11EdgeS004G020082P03LogK)) = N3.frac (738656629153) 1099511627776 := root129_rdn_cert (738656629153 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P03LogDown = N3.frac (738656629153) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (738656629153 : Int) * 1099511627776 = (738656629153 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082P03LogArgument / pow2z q11EdgeS004G020082P03LogK)) = q11EdgeS004G020082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P03LogUp_exact : rup (q11EdgeS004G020082P03LogArgument / pow2z q11EdgeS004G020082P03LogK) = q11EdgeS004G020082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G020082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P03LogArgument = N3.frac (5567687796862557228412298948528819563491681) (2071915837095456147459742401655958626562500) := rfl
  have hInt10 : (2071915837095456147459742401655958626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5567687796862557228412298948528819563491681 : Int) * 1 * (8287663348381824589838969606623834506250000 : Int) = (5567687796862557228412298948528819563491681 : Int) * 2071915837095456147459742401655958626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P03LogArgument / pow2z q11EdgeS004G020082P03LogK) = N3.frac (5567687796862557228412298948528819563491681) (8287663348381824589838969606623834506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8287663348381824589838969606623834506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((738656629154 : Int)-1) * 8287663348381824589838969606623834506250000 < (5567687796862557228412298948528819563491681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6337875255381748247675621448580847838281455 rfl
  have hInt18 : (5567687796862557228412298948528819563491681 : Int) * 1099511627776 ≤ (738656629154 : Int) * 8287663348381824589838969606623834506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1949788093000076342163348158042986667968544 rfl
  have hBridge19 : (rup (q11EdgeS004G020082P03LogArgument / pow2z q11EdgeS004G020082P03LogK)) = N3.frac (738656629154) 1099511627776 := root129_rup_cert (738656629154 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P03LogUp = N3.frac (369328314577) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (738656629154 : Int) * 549755813888 = (369328314577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082P03LogArgument / pow2z q11EdgeS004G020082P03LogK)) = q11EdgeS004G020082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P03LogY_exact : logCoordinate q11EdgeS004G020082P03LogDown = q11EdgeS004G020082P03LogY := by
  have hBridge1 : q11EdgeS004G020082P03LogDown = N3.frac (738656629153) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738656629153 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-360854998623 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082P03LogDown - (1 : Rat)) = N3.frac (-360854998623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((738656629153 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1838168256929 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082P03LogDown + (1 : Rat)) = N3.frac (1838168256929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-360854998623 : Int) * 1099511627776 * (1838168256929 : Int) = (-360854998623 : Int) * 1099511627776 * (1838168256929 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082P03LogDown - (1 : Rat)) / (q11EdgeS004G020082P03LogDown + (1 : Rat))) = N3.frac (-360854998623) (1838168256929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082P03LogDown = ((q11EdgeS004G020082P03LogDown - (1 : Rat)) / (q11EdgeS004G020082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082P03LogDown = N3.frac (-360854998623) (1838168256929) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt23 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-360854998623 : Int) * 1838168256929 = (-360854998623 : Int) * 1838168256929 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082P03LogDown = q11EdgeS004G020082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082P03LogH0 : Rat := ((24540859173696976035590234262267155139210576483187803149286099319773933663350448739851022048457508816581101090603435115348116 : Rat) / 24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055)
def q11EdgeS004G020082P03LogH1 : Rat := ((7339240746635237017837792021157413913437273742471414137709096959887507114500495877809848337998978327 : Rat) / 21506316888831946350794082683952423547729626724144921956534871632713602153080796177856974527912710565)
def q11EdgeS004G020082P03LogH2 : Rat := ((436372433260534291263491225332751464345103855341499238097461590816951351456 : Rat) / 2121652541277828977840937366060681730118686059621411190052623549349242305655)
def q11EdgeS004G020082P03LogH3 : Rat := ((129466826494924551191947928257690436205495212659895 : Rat) / 879086829351170865065487780903749266128330527583437)
def q11EdgeS004G020082P03LogH4 : Rat := ((38339434918876227708686612 : Rat) / 334507391537358417494593059)
def q11EdgeS004G020082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P03LogP1 : Rat := ((130216330031205331896129 : Rat) / 3378862540781398156511041)
def q11EdgeS004G020082P03LogP2 : Rat := ((16956292606795787592865491911887565930445184641 : Rat) / 11416712069495725520331010141607133326341954903681)
def q11EdgeS004G020082P03LogP3 : Rat := ((2207986194192207258325419479087045461490841941275145063762434038154689 : Rat) / 38575500750505981415289770292012395093067019265843839819138609988168041921)
def q11EdgeS004G020082P03LogP4 : Rat := ((287515858967277485790336635609142529293152430015589349027260314096260904242019951624582298881 : Rat) / 130341314477769371822994440508802566955937131661484375494150737167961225170186643502163481987349761)
def q11EdgeS004G020082P03LogP5 : Rat := ((37439259980488492095719297446992511990890061751767191062453102810172615551864815277330369299793102332707845524931649 : Rat) / 440405385005143056062202271491251485500882734225532297704422089865567483446040625038331300123638140638296386570737925211201)
def q11EdgeS004G020082P03LogP6 : Rat := ((4875203033743387581575179168318710742100391867861640774020099024646836568438264105150757917623743565090723106526836279837679761832292686721 : Rat) / 1488069258152287535430249207926322370833644999535238147571525430721308310675683067945489836311045836211898631053743054131222049319334851983213370241)
theorem q11EdgeS004G020082P03LogH6_exact : hsum (q11EdgeS004G020082P03LogY ^ 2) 6 0 = q11EdgeS004G020082P03LogH6 := by
  have hBridge1 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt2 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge6 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge8 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082P03LogH5_exact : hsum (q11EdgeS004G020082P03LogY ^ 2) 5 1 = q11EdgeS004G020082P03LogH5 := by
  have hBridge1 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt2 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge6 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge8 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130216330031205331896129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3378862540781398156511041 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH6)) = q11EdgeS004G020082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P03LogY ^ 2) 5 0 q11EdgeS004G020082P03LogH6 q11EdgeS004G020082P03LogH5 q11EdgeS004G020082P03LogH6_exact hBridge32
theorem q11EdgeS004G020082P03LogH4_exact : hsum (q11EdgeS004G020082P03LogY ^ 2) 4 2 = q11EdgeS004G020082P03LogH4 := by
  have hBridge1 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt2 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge6 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge8 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P03LogH4 = N3.frac (38339434918876227708686612) (334507391537358417494593059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37167487948595379721621451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130216330031205331896129 : Int) * (1 : Int) * (37167487948595379721621451 : Int) = (130216330031205331896129 : Int) * 3378862540781398156511041 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH5) = N3.frac (130216330031205331896129) (37167487948595379721621451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37167487948595379721621451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334507391537358417494593059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37167487948595379721621451 + (130216330031205331896129 : Int) * 9) * (334507391537358417494593059 : Int) = (38339434918876227708686612 : Int) * 9 * 37167487948595379721621451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH5)) = N3.frac (38339434918876227708686612) (334507391537358417494593059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334507391537358417494593059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334507391537358417494593059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38339434918876227708686612 : Int) * 334507391537358417494593059 = (38339434918876227708686612 : Int) * 334507391537358417494593059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH5)) = q11EdgeS004G020082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P03LogY ^ 2) 4 1 q11EdgeS004G020082P03LogH5 q11EdgeS004G020082P03LogH4 q11EdgeS004G020082P03LogH5_exact hBridge32
theorem q11EdgeS004G020082P03LogH3_exact : hsum (q11EdgeS004G020082P03LogY ^ 2) 3 3 = q11EdgeS004G020082P03LogH3 := by
  have hBridge1 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt2 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge6 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge8 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P03LogH3 = N3.frac (129466826494924551191947928257690436205495212659895) (879086829351170865065487780903749266128330527583437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P03LogH4 = N3.frac (38339434918876227708686612) (334507391537358417494593059) := rfl
  have hInt19 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334507391537358417494593059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125583832764452980723641111557678466589761503940491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130216330031205331896129 : Int) * (38339434918876227708686612 : Int) * (125583832764452980723641111557678466589761503940491 : Int) = (554713390067367209758116671430281373676244102772 : Int) * 3378862540781398156511041 * 334507391537358417494593059 := rfl
  have hBridge23 : ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH4) = N3.frac (554713390067367209758116671430281373676244102772) (125583832764452980723641111557678466589761503940491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125583832764452980723641111557678466589761503940491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (879086829351170865065487780903749266128330527583437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125583832764452980723641111557678466589761503940491 + (554713390067367209758116671430281373676244102772 : Int) * 7) * (879086829351170865065487780903749266128330527583437 : Int) = (129466826494924551191947928257690436205495212659895 : Int) * 7 * 125583832764452980723641111557678466589761503940491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH4)) = N3.frac (129466826494924551191947928257690436205495212659895) (879086829351170865065487780903749266128330527583437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (879086829351170865065487780903749266128330527583437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (879086829351170865065487780903749266128330527583437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129466826494924551191947928257690436205495212659895 : Int) * 879086829351170865065487780903749266128330527583437 = (129466826494924551191947928257690436205495212659895 : Int) * 879086829351170865065487780903749266128330527583437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH4)) = q11EdgeS004G020082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P03LogY ^ 2) 3 2 q11EdgeS004G020082P03LogH4 q11EdgeS004G020082P03LogH3 q11EdgeS004G020082P03LogH4_exact hBridge32
theorem q11EdgeS004G020082P03LogH2_exact : hsum (q11EdgeS004G020082P03LogY ^ 2) 2 4 = q11EdgeS004G020082P03LogH2 := by
  have hBridge1 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt2 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge6 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge8 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P03LogH2 = N3.frac (436372433260534291263491225332751464345103855341499238097461590816951351456) (2121652541277828977840937366060681730118686059621411190052623549349242305655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P03LogH3 = N3.frac (129466826494924551191947928257690436205495212659895) (879086829351170865065487780903749266128330527583437) := rfl
  have hInt19 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (879086829351170865065487780903749266128330527583437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (424330508255565795568187473212136346023737211924282238010524709869848461131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130216330031205331896129 : Int) * (129466826494924551191947928257690436205495212659895 : Int) * (424330508255565795568187473212136346023737211924282238010524709869848461131 : Int) = (2408385000993699139060750424123023664273328683443400017387376189420578065 : Int) * 3378862540781398156511041 * 879086829351170865065487780903749266128330527583437 := rfl
  have hBridge23 : ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH3) = N3.frac (2408385000993699139060750424123023664273328683443400017387376189420578065) (424330508255565795568187473212136346023737211924282238010524709869848461131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (424330508255565795568187473212136346023737211924282238010524709869848461131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2121652541277828977840937366060681730118686059621411190052623549349242305655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 424330508255565795568187473212136346023737211924282238010524709869848461131 + (2408385000993699139060750424123023664273328683443400017387376189420578065 : Int) * 5) * (2121652541277828977840937366060681730118686059621411190052623549349242305655 : Int) = (436372433260534291263491225332751464345103855341499238097461590816951351456 : Int) * 5 * 424330508255565795568187473212136346023737211924282238010524709869848461131 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH3)) = N3.frac (436372433260534291263491225332751464345103855341499238097461590816951351456) (2121652541277828977840937366060681730118686059621411190052623549349242305655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2121652541277828977840937366060681730118686059621411190052623549349242305655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2121652541277828977840937366060681730118686059621411190052623549349242305655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (436372433260534291263491225332751464345103855341499238097461590816951351456 : Int) * 2121652541277828977840937366060681730118686059621411190052623549349242305655 = (436372433260534291263491225332751464345103855341499238097461590816951351456 : Int) * 2121652541277828977840937366060681730118686059621411190052623549349242305655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH3)) = q11EdgeS004G020082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P03LogY ^ 2) 2 3 q11EdgeS004G020082P03LogH3 q11EdgeS004G020082P03LogH2 q11EdgeS004G020082P03LogH3_exact hBridge32
theorem q11EdgeS004G020082P03LogH1_exact : hsum (q11EdgeS004G020082P03LogY ^ 2) 1 5 = q11EdgeS004G020082P03LogH1 := by
  have hBridge1 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt2 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge6 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge8 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P03LogH1 = N3.frac (7339240746635237017837792021157413913437273742471414137709096959887507114500495877809848337998978327) (21506316888831946350794082683952423547729626724144921956534871632713602153080796177856974527912710565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P03LogH2 = N3.frac (436372433260534291263491225332751464345103855341499238097461590816951351456) (2121652541277828977840937366060681730118686059621411190052623549349242305655) := rfl
  have hInt19 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2121652541277828977840937366060681730118686059621411190052623549349242305655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7168772296277315450264694227984141182576542241381640652178290544237867384360265392618991509304236855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130216330031205331896129 : Int) * (436372433260534291263491225332751464345103855341499238097461590816951351456 : Int) * (7168772296277315450264694227984141182576542241381640652178290544237867384360265392618991509304236855 : Int) = (56822816785973855857699264391090910286910500363257828510268805216546576713410161730285609564913824 : Int) * 3378862540781398156511041 * 2121652541277828977840937366060681730118686059621411190052623549349242305655 := rfl
  have hBridge23 : ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH2) = N3.frac (56822816785973855857699264391090910286910500363257828510268805216546576713410161730285609564913824) (7168772296277315450264694227984141182576542241381640652178290544237867384360265392618991509304236855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7168772296277315450264694227984141182576542241381640652178290544237867384360265392618991509304236855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21506316888831946350794082683952423547729626724144921956534871632713602153080796177856974527912710565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7168772296277315450264694227984141182576542241381640652178290544237867384360265392618991509304236855 + (56822816785973855857699264391090910286910500363257828510268805216546576713410161730285609564913824 : Int) * 3) * (21506316888831946350794082683952423547729626724144921956534871632713602153080796177856974527912710565 : Int) = (7339240746635237017837792021157413913437273742471414137709096959887507114500495877809848337998978327 : Int) * 3 * 7168772296277315450264694227984141182576542241381640652178290544237867384360265392618991509304236855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH2)) = N3.frac (7339240746635237017837792021157413913437273742471414137709096959887507114500495877809848337998978327) (21506316888831946350794082683952423547729626724144921956534871632713602153080796177856974527912710565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21506316888831946350794082683952423547729626724144921956534871632713602153080796177856974527912710565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21506316888831946350794082683952423547729626724144921956534871632713602153080796177856974527912710565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7339240746635237017837792021157413913437273742471414137709096959887507114500495877809848337998978327 : Int) * 21506316888831946350794082683952423547729626724144921956534871632713602153080796177856974527912710565 = (7339240746635237017837792021157413913437273742471414137709096959887507114500495877809848337998978327 : Int) * 21506316888831946350794082683952423547729626724144921956534871632713602153080796177856974527912710565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH2)) = q11EdgeS004G020082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P03LogY ^ 2) 1 4 q11EdgeS004G020082P03LogH2 q11EdgeS004G020082P03LogH1 q11EdgeS004G020082P03LogH2_exact hBridge32
theorem q11EdgeS004G020082P03LogH0_exact : hsum (q11EdgeS004G020082P03LogY ^ 2) 0 6 = q11EdgeS004G020082P03LogH0 := by
  have hBridge1 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt2 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge6 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge8 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P03LogH0 = N3.frac (24540859173696976035590234262267155139210576483187803149286099319773933663350448739851022048457508816581101090603435115348116) (24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P03LogH1 = N3.frac (7339240746635237017837792021157413913437273742471414137709096959887507114500495877809848337998978327) (21506316888831946350794082683952423547729626724144921956534871632713602153080796177856974527912710565) := rfl
  have hInt19 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21506316888831946350794082683952423547729626724144921956534871632713602153080796177856974527912710565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130216330031205331896129 : Int) * (7339240746635237017837792021157413913437273742471414137709096959887507114500495877809848337998978327 : Int) * (24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 : Int) = (318562998414107952169109330248323436662026100783526775542884377167722073818214362742800541657411081474799829212849228732061 : Int) * 3378862540781398156511041 * 21506316888831946350794082683952423547729626724144921956534871632713602153080796177856974527912710565 := rfl
  have hBridge23 : ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH1) = N3.frac (318562998414107952169109330248323436662026100783526775542884377167722073818214362742800541657411081474799829212849228732061) (24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 + (318562998414107952169109330248323436662026100783526775542884377167722073818214362742800541657411081474799829212849228732061 : Int) * 1) * (24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 : Int) = (24540859173696976035590234262267155139210576483187803149286099319773933663350448739851022048457508816581101090603435115348116 : Int) * 1 * 24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH1)) = N3.frac (24540859173696976035590234262267155139210576483187803149286099319773933663350448739851022048457508816581101090603435115348116) (24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24540859173696976035590234262267155139210576483187803149286099319773933663350448739851022048457508816581101090603435115348116 : Int) * 24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 = (24540859173696976035590234262267155139210576483187803149286099319773933663350448739851022048457508816581101090603435115348116 : Int) * 24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P03LogY ^ 2) * q11EdgeS004G020082P03LogH1)) = q11EdgeS004G020082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P03LogY ^ 2) 0 5 q11EdgeS004G020082P03LogH1 q11EdgeS004G020082P03LogH0 q11EdgeS004G020082P03LogH1_exact hBridge32
theorem q11EdgeS004G020082P03LogP0_exact : (q11EdgeS004G020082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P03LogP0 := by
  have hBridge1 : q11EdgeS004G020082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082P03LogP1_exact : (q11EdgeS004G020082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P03LogP1 := by
  have hBridge1 : q11EdgeS004G020082P03LogP1 = N3.frac (130216330031205331896129) (3378862540781398156511041) := rfl
  have hBridge2 : q11EdgeS004G020082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt4 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge8 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge10 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (130216330031205331896129 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1 * 3378862540781398156511041 := rfl
  have hBridge15 : (q11EdgeS004G020082P03LogP0 * (q11EdgeS004G020082P03LogY ^ 2)) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130216330031205331896129 : Int) * 3378862540781398156511041 = (130216330031205331896129 : Int) * 3378862540781398156511041 := rfl
  have hBridge19 : (q11EdgeS004G020082P03LogP0 * (q11EdgeS004G020082P03LogY ^ 2)) = q11EdgeS004G020082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P03LogY ^ 2) 0 q11EdgeS004G020082P03LogP0 q11EdgeS004G020082P03LogP1 q11EdgeS004G020082P03LogP0_exact hBridge19
theorem q11EdgeS004G020082P03LogP2_exact : (q11EdgeS004G020082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P03LogP2 := by
  have hBridge1 : q11EdgeS004G020082P03LogP2 = N3.frac (16956292606795787592865491911887565930445184641) (11416712069495725520331010141607133326341954903681) := rfl
  have hBridge2 : q11EdgeS004G020082P03LogP1 = N3.frac (130216330031205331896129) (3378862540781398156511041) := rfl
  have hBridge3 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt4 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge8 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge10 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge9.trans hBridge8
  have hInt11 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11416712069495725520331010141607133326341954903681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130216330031205331896129 : Int) * (130216330031205331896129 : Int) * (11416712069495725520331010141607133326341954903681 : Int) = (16956292606795787592865491911887565930445184641 : Int) * 3378862540781398156511041 * 3378862540781398156511041 := rfl
  have hBridge15 : (q11EdgeS004G020082P03LogP1 * (q11EdgeS004G020082P03LogY ^ 2)) = N3.frac (16956292606795787592865491911887565930445184641) (11416712069495725520331010141607133326341954903681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11416712069495725520331010141607133326341954903681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11416712069495725520331010141607133326341954903681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16956292606795787592865491911887565930445184641 : Int) * 11416712069495725520331010141607133326341954903681 = (16956292606795787592865491911887565930445184641 : Int) * 11416712069495725520331010141607133326341954903681 := rfl
  have hBridge19 : (q11EdgeS004G020082P03LogP1 * (q11EdgeS004G020082P03LogY ^ 2)) = q11EdgeS004G020082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P03LogY ^ 2) 1 q11EdgeS004G020082P03LogP1 q11EdgeS004G020082P03LogP2 q11EdgeS004G020082P03LogP1_exact hBridge19
theorem q11EdgeS004G020082P03LogP3_exact : (q11EdgeS004G020082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P03LogP3 := by
  have hBridge1 : q11EdgeS004G020082P03LogP3 = N3.frac (2207986194192207258325419479087045461490841941275145063762434038154689) (38575500750505981415289770292012395093067019265843839819138609988168041921) := rfl
  have hBridge2 : q11EdgeS004G020082P03LogP2 = N3.frac (16956292606795787592865491911887565930445184641) (11416712069495725520331010141607133326341954903681) := rfl
  have hBridge3 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt4 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge8 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge10 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge9.trans hBridge8
  have hInt11 : (11416712069495725520331010141607133326341954903681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38575500750505981415289770292012395093067019265843839819138609988168041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16956292606795787592865491911887565930445184641 : Int) * (130216330031205331896129 : Int) * (38575500750505981415289770292012395093067019265843839819138609988168041921 : Int) = (2207986194192207258325419479087045461490841941275145063762434038154689 : Int) * 11416712069495725520331010141607133326341954903681 * 3378862540781398156511041 := rfl
  have hBridge15 : (q11EdgeS004G020082P03LogP2 * (q11EdgeS004G020082P03LogY ^ 2)) = N3.frac (2207986194192207258325419479087045461490841941275145063762434038154689) (38575500750505981415289770292012395093067019265843839819138609988168041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38575500750505981415289770292012395093067019265843839819138609988168041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38575500750505981415289770292012395093067019265843839819138609988168041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2207986194192207258325419479087045461490841941275145063762434038154689 : Int) * 38575500750505981415289770292012395093067019265843839819138609988168041921 = (2207986194192207258325419479087045461490841941275145063762434038154689 : Int) * 38575500750505981415289770292012395093067019265843839819138609988168041921 := rfl
  have hBridge19 : (q11EdgeS004G020082P03LogP2 * (q11EdgeS004G020082P03LogY ^ 2)) = q11EdgeS004G020082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P03LogY ^ 2) 2 q11EdgeS004G020082P03LogP2 q11EdgeS004G020082P03LogP3 q11EdgeS004G020082P03LogP2_exact hBridge19
theorem q11EdgeS004G020082P03LogP4_exact : (q11EdgeS004G020082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P03LogP4 := by
  have hBridge1 : q11EdgeS004G020082P03LogP4 = N3.frac (287515858967277485790336635609142529293152430015589349027260314096260904242019951624582298881) (130341314477769371822994440508802566955937131661484375494150737167961225170186643502163481987349761) := rfl
  have hBridge2 : q11EdgeS004G020082P03LogP3 = N3.frac (2207986194192207258325419479087045461490841941275145063762434038154689) (38575500750505981415289770292012395093067019265843839819138609988168041921) := rfl
  have hBridge3 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt4 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge8 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge10 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge9.trans hBridge8
  have hInt11 : (38575500750505981415289770292012395093067019265843839819138609988168041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130341314477769371822994440508802566955937131661484375494150737167961225170186643502163481987349761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2207986194192207258325419479087045461490841941275145063762434038154689 : Int) * (130216330031205331896129 : Int) * (130341314477769371822994440508802566955937131661484375494150737167961225170186643502163481987349761 : Int) = (287515858967277485790336635609142529293152430015589349027260314096260904242019951624582298881 : Int) * 38575500750505981415289770292012395093067019265843839819138609988168041921 * 3378862540781398156511041 := rfl
  have hBridge15 : (q11EdgeS004G020082P03LogP3 * (q11EdgeS004G020082P03LogY ^ 2)) = N3.frac (287515858967277485790336635609142529293152430015589349027260314096260904242019951624582298881) (130341314477769371822994440508802566955937131661484375494150737167961225170186643502163481987349761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130341314477769371822994440508802566955937131661484375494150737167961225170186643502163481987349761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130341314477769371822994440508802566955937131661484375494150737167961225170186643502163481987349761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (287515858967277485790336635609142529293152430015589349027260314096260904242019951624582298881 : Int) * 130341314477769371822994440508802566955937131661484375494150737167961225170186643502163481987349761 = (287515858967277485790336635609142529293152430015589349027260314096260904242019951624582298881 : Int) * 130341314477769371822994440508802566955937131661484375494150737167961225170186643502163481987349761 := rfl
  have hBridge19 : (q11EdgeS004G020082P03LogP3 * (q11EdgeS004G020082P03LogY ^ 2)) = q11EdgeS004G020082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P03LogY ^ 2) 3 q11EdgeS004G020082P03LogP3 q11EdgeS004G020082P03LogP4 q11EdgeS004G020082P03LogP3_exact hBridge19
theorem q11EdgeS004G020082P03LogP5_exact : (q11EdgeS004G020082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P03LogP5 := by
  have hBridge1 : q11EdgeS004G020082P03LogP5 = N3.frac (37439259980488492095719297446992511990890061751767191062453102810172615551864815277330369299793102332707845524931649) (440405385005143056062202271491251485500882734225532297704422089865567483446040625038331300123638140638296386570737925211201) := rfl
  have hBridge2 : q11EdgeS004G020082P03LogP4 = N3.frac (287515858967277485790336635609142529293152430015589349027260314096260904242019951624582298881) (130341314477769371822994440508802566955937131661484375494150737167961225170186643502163481987349761) := rfl
  have hBridge3 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt4 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge8 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge10 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge9.trans hBridge8
  have hInt11 : (130341314477769371822994440508802566955937131661484375494150737167961225170186643502163481987349761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (440405385005143056062202271491251485500882734225532297704422089865567483446040625038331300123638140638296386570737925211201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (287515858967277485790336635609142529293152430015589349027260314096260904242019951624582298881 : Int) * (130216330031205331896129 : Int) * (440405385005143056062202271491251485500882734225532297704422089865567483446040625038331300123638140638296386570737925211201 : Int) = (37439259980488492095719297446992511990890061751767191062453102810172615551864815277330369299793102332707845524931649 : Int) * 130341314477769371822994440508802566955937131661484375494150737167961225170186643502163481987349761 * 3378862540781398156511041 := rfl
  have hBridge15 : (q11EdgeS004G020082P03LogP4 * (q11EdgeS004G020082P03LogY ^ 2)) = N3.frac (37439259980488492095719297446992511990890061751767191062453102810172615551864815277330369299793102332707845524931649) (440405385005143056062202271491251485500882734225532297704422089865567483446040625038331300123638140638296386570737925211201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (440405385005143056062202271491251485500882734225532297704422089865567483446040625038331300123638140638296386570737925211201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (440405385005143056062202271491251485500882734225532297704422089865567483446040625038331300123638140638296386570737925211201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37439259980488492095719297446992511990890061751767191062453102810172615551864815277330369299793102332707845524931649 : Int) * 440405385005143056062202271491251485500882734225532297704422089865567483446040625038331300123638140638296386570737925211201 = (37439259980488492095719297446992511990890061751767191062453102810172615551864815277330369299793102332707845524931649 : Int) * 440405385005143056062202271491251485500882734225532297704422089865567483446040625038331300123638140638296386570737925211201 := rfl
  have hBridge19 : (q11EdgeS004G020082P03LogP4 * (q11EdgeS004G020082P03LogY ^ 2)) = q11EdgeS004G020082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P03LogY ^ 2) 4 q11EdgeS004G020082P03LogP4 q11EdgeS004G020082P03LogP5 q11EdgeS004G020082P03LogP4_exact hBridge19
theorem q11EdgeS004G020082P03LogP6_exact : (q11EdgeS004G020082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P03LogP6 := by
  have hBridge1 : q11EdgeS004G020082P03LogP6 = N3.frac (4875203033743387581575179168318710742100391867861640774020099024646836568438264105150757917623743565090723106526836279837679761832292686721) (1488069258152287535430249207926322370833644999535238147571525430721308310675683067945489836311045836211898631053743054131222049319334851983213370241) := rfl
  have hBridge2 : q11EdgeS004G020082P03LogP5 = N3.frac (37439259980488492095719297446992511990890061751767191062453102810172615551864815277330369299793102332707845524931649) (440405385005143056062202271491251485500882734225532297704422089865567483446040625038331300123638140638296386570737925211201) := rfl
  have hBridge3 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hInt4 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge8 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge10 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge9.trans hBridge8
  have hInt11 : (440405385005143056062202271491251485500882734225532297704422089865567483446040625038331300123638140638296386570737925211201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1488069258152287535430249207926322370833644999535238147571525430721308310675683067945489836311045836211898631053743054131222049319334851983213370241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37439259980488492095719297446992511990890061751767191062453102810172615551864815277330369299793102332707845524931649 : Int) * (130216330031205331896129 : Int) * (1488069258152287535430249207926322370833644999535238147571525430721308310675683067945489836311045836211898631053743054131222049319334851983213370241 : Int) = (4875203033743387581575179168318710742100391867861640774020099024646836568438264105150757917623743565090723106526836279837679761832292686721 : Int) * 440405385005143056062202271491251485500882734225532297704422089865567483446040625038331300123638140638296386570737925211201 * 3378862540781398156511041 := rfl
  have hBridge15 : (q11EdgeS004G020082P03LogP5 * (q11EdgeS004G020082P03LogY ^ 2)) = N3.frac (4875203033743387581575179168318710742100391867861640774020099024646836568438264105150757917623743565090723106526836279837679761832292686721) (1488069258152287535430249207926322370833644999535238147571525430721308310675683067945489836311045836211898631053743054131222049319334851983213370241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1488069258152287535430249207926322370833644999535238147571525430721308310675683067945489836311045836211898631053743054131222049319334851983213370241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1488069258152287535430249207926322370833644999535238147571525430721308310675683067945489836311045836211898631053743054131222049319334851983213370241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4875203033743387581575179168318710742100391867861640774020099024646836568438264105150757917623743565090723106526836279837679761832292686721 : Int) * 1488069258152287535430249207926322370833644999535238147571525430721308310675683067945489836311045836211898631053743054131222049319334851983213370241 = (4875203033743387581575179168318710742100391867861640774020099024646836568438264105150757917623743565090723106526836279837679761832292686721 : Int) * 1488069258152287535430249207926322370833644999535238147571525430721308310675683067945489836311045836211898631053743054131222049319334851983213370241 := rfl
  have hBridge19 : (q11EdgeS004G020082P03LogP5 * (q11EdgeS004G020082P03LogY ^ 2)) = q11EdgeS004G020082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P03LogY ^ 2) 5 q11EdgeS004G020082P03LogP5 q11EdgeS004G020082P03LogP6 q11EdgeS004G020082P03LogP5_exact hBridge19
def q11EdgeS004G020082P03LogPositive : QI := ⟨((271718500097 : Rat) / 274877906944), ((271718500833 : Rat) / 274877906944)⟩
theorem q11EdgeS004G020082P03LogPositive_exact : logPos q11EdgeS004G020082P03LogArgument q11EdgeS004G020082P03LogK = q11EdgeS004G020082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082P03LogArgument q11EdgeS004G020082P03LogK q11EdgeS004G020082P03LogDown q11EdgeS004G020082P03LogUp q11EdgeS004G020082P03LogY q11EdgeS004G020082P03LogH0 q11EdgeS004G020082P03LogP6 q11EdgeS004G020082P03LogPositive
    q11EdgeS004G020082P03LogDown_exact q11EdgeS004G020082P03LogUp_exact q11EdgeS004G020082P03LogY_exact q11EdgeS004G020082P03LogH0_exact q11EdgeS004G020082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P03LogDown = N3.frac (738656629153) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082P03LogUp = N3.frac (369328314577) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G020082P03LogY = N3.frac (-360854998623) (1838168256929) := rfl
  have hBridge7 : q11EdgeS004G020082P03LogH0 = N3.frac (24540859173696976035590234262267155139210576483187803149286099319773933663350448739851022048457508816581101090603435115348116) (24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055) := rfl
  have hBridge8 : q11EdgeS004G020082P03LogP6 = N3.frac (4875203033743387581575179168318710742100391867861640774020099024646836568438264105150757917623743565090723106526836279837679761832292686721) (1488069258152287535430249207926322370833644999535238147571525430721308310675683067945489836311045836211898631053743054131222049319334851983213370241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (738656629153 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738656629152 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1838168256929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1838168256928 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-360854998623 : Int) * 1 < (0 : Int) * 1838168256929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360854998622 rfl
  have hBridge16 : q11EdgeS004G020082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G020082P03LogY) = N3.frac (360854998623) (1838168256929) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-360854998623) (1838168256929))
  have hInt18 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-360854998623 : Int) * (24540859173696976035590234262267155139210576483187803149286099319773933663350448739851022048457508816581101090603435115348116 : Int) * (44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095 : Int) = (-8855691703331659205142177983702661688617959950147770888086030433470064068759619525585372646521276983281383593617526376788014245345644268 : Int) * 1838168256929 * 24222296175282868083421124932018831702548550382404276373743214942606211589532234377108221506800097735106301261390585886616055 := rfl
  have hBridge22 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogH0) = N3.frac (-8855691703331659205142177983702661688617959950147770888086030433470064068759619525585372646521276983281383593617526376788014245345644268) (44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8855691703331659205142177983702661688617959950147770888086030433470064068759619525585372646521276983281383593617526376788014245345644268 : Int) * (44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095 : Int) = (-17711383406663318410284355967405323377235919900295541776172060866940128137519239051170745293042553966562767187235052753576028490691288536 : Int) * 1 * 44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogH0)) = N3.frac (-17711383406663318410284355967405323377235919900295541776172060866940128137519239051170745293042553966562767187235052753576028490691288536) (44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1488069258152287535430249207926322370833644999535238147571525430721308310675683067945489836311045836211898631053743054131222049319334851983213370241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2735321674447420502235834516594010883052619977423265720834457775342583244613121947231800125598960656218648934933700140333429326833973015767663539544186490649889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (360854998623 : Int) * (4875203033743387581575179168318710742100391867861640774020099024646836568438264105150757917623743565090723106526836279837679761832292686721 : Int) * (2735321674447420502235834516594010883052619977423265720834457775342583244613121947231800125598960656218648934933700140333429326833973015767663539544186490649889 : Int) = (1759241384028315548284666578954626650065772215604972779463543487713257852965095838924687075571522331612917997475815788073372373119506945423639425385183 : Int) * 1838168256929 * 1488069258152287535430249207926322370833644999535238147571525430721308310675683067945489836311045836211898631053743054131222049319334851983213370241 := rfl
  have hBridge32 : ((-q11EdgeS004G020082P03LogY) * q11EdgeS004G020082P03LogP6) = N3.frac (1759241384028315548284666578954626650065772215604972779463543487713257852965095838924687075571522331612917997475815788073372373119506945423639425385183) (2735321674447420502235834516594010883052619977423265720834457775342583244613121947231800125598960656218648934933700140333429326833973015767663539544186490649889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1838168256929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-360854998623 : Int) * (-360854998623 : Int) * (3378862540781398156511041 : Int) = (130216330031205331896129 : Int) * 1838168256929 * 1838168256929 := rfl
  have hBridge37 : (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) = N3.frac (130216330031205331896129) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G020082P03LogY ^ 2) = (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogY) := pow_two q11EdgeS004G020082P03LogY
  have hBridge39 : (q11EdgeS004G020082P03LogY ^ 2) = N3.frac (130216330031205331896129) (3378862540781398156511041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3378862540781398156511041 - (130216330031205331896129 : Int) * 1) * (3378862540781398156511041 : Int) = (3248646210750192824614912 : Int) * 1 * 3378862540781398156511041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G020082P03LogY ^ 2)) = N3.frac (3248646210750192824614912) (3378862540781398156511041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2735321674447420502235834516594010883052619977423265720834457775342583244613121947231800125598960656218648934933700140333429326833973015767663539544186490649889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3378862540781398156511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2629906450950644798790634779922022306974206070339745791105050103687694206406929107748889374266235687455322128856238900841102340783711018824158535337620273102848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3248646210750192824614912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1759241384028315548284666578954626650065772215604972779463543487713257852965095838924687075571522331612917997475815788073372373119506945423639425385183 : Int) * 3378862540781398156511041 * (2629906450950644798790634779922022306974206070339745791105050103687694206406929107748889374266235687455322128856238900841102340783711018824158535337620273102848 : Int) = (1759241384028315548284666578954626650065772215604972779463543487713257852965095838924687075571522331612917997475815788073372373119506945423639425385183 : Int) * 2735321674447420502235834516594010883052619977423265720834457775342583244613121947231800125598960656218648934933700140333429326833973015767663539544186490649889 * (3248646210750192824614912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G020082P03LogY) * q11EdgeS004G020082P03LogP6) / ((1 : Rat) - (q11EdgeS004G020082P03LogY ^ 2))) = N3.frac (1759241384028315548284666578954626650065772215604972779463543487713257852965095838924687075571522331612917997475815788073372373119506945423639425385183) (2629906450950644798790634779922022306974206070339745791105050103687694206406929107748889374266235687455322128856238900841102340783711018824158535337620273102848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2629906450950644798790634779922022306974206070339745791105050103687694206406929107748889374266235687455322128856238900841102340783711018824158535337620273102848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1314953225475322399395317389961011153487103035169872895552525051843847103203464553874444687133117843727661064428119450420551170391855509412079267668810136551424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1759241384028315548284666578954626650065772215604972779463543487713257852965095838924687075571522331612917997475815788073372373119506945423639425385183 : Int) * (1314953225475322399395317389961011153487103035169872895552525051843847103203464553874444687133117843727661064428119450420551170391855509412079267668810136551424 : Int) = (1759241384028315548284666578954626650065772215604972779463543487713257852965095838924687075571522331612917997475815788073372373119506945423639425385183 : Int) * 1 * 2629906450950644798790634779922022306974206070339745791105050103687694206406929107748889374266235687455322128856238900841102340783711018824158535337620273102848 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G020082P03LogY) * q11EdgeS004G020082P03LogP6) / ((1 : Rat) - (q11EdgeS004G020082P03LogY ^ 2)))) = N3.frac (1759241384028315548284666578954626650065772215604972779463543487713257852965095838924687075571522331612917997475815788073372373119506945423639425385183) (1314953225475322399395317389961011153487103035169872895552525051843847103203464553874444687133117843727661064428119450420551170391855509412079267668810136551424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G020082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G020082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G020082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G020082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((369328314577 : Int) * 1099511627776 - (738656629153 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G020082P03LogUp - q11EdgeS004G020082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (738656629153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (738656629153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (738656629153 : Int) = (1 : Int) * 1099511627776 * (738656629153 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G020082P03LogUp - q11EdgeS004G020082P03LogDown) / q11EdgeS004G020082P03LogDown) = N3.frac (1) (738656629153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1314953225475322399395317389961011153487103035169872895552525051843847103203464553874444687133117843727661064428119450420551170391855509412079267668810136551424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17711383406663318410284355967405323377235919900295541776172060866940128137519239051170745293042553966562767187235052753576028490691288536 : Int) * 1314953225475322399395317389961011153487103035169872895552525051843847103203464553874444687133117843727661064428119450420551170391855509412079267668810136551424 - (1759241384028315548284666578954626650065772215604972779463543487713257852965095838924687075571522331612917997475815788073372373119506945423639425385183 : Int) * 44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095) * (72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320 : Int) = (-28769009392358591544195322897948038552402314180412303830194222240835585827831907915024843206130351433033931634664000531764005432419246748290855423444482036309481 : Int) * 44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095 * 1314953225475322399395317389961011153487103035169872895552525051843847103203464553874444687133117843727661064428119450420551170391855509412079267668810136551424 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P03LogY) * q11EdgeS004G020082P03LogP6) / ((1 : Rat) - (q11EdgeS004G020082P03LogY ^ 2))))) = N3.frac (-28769009392358591544195322897948038552402314180412303830194222240835585827831907915024843206130351433033931634664000531764005432419246748290855423444482036309481) (72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G020082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6897204151262543865846868176255761474780146306452084470309150490895422999972395941075750140411518230917106489519745805085212170748906423345981571367698432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28769009392358591544195322897948038552402314180412303830194222240835585827831907915024843206130351433033931634664000531764005432419246748290855423444482036309481 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320) * (6897204151262543865846868176255761474780146306452084470309150490895422999972395941075750140411518230917106489519745805085212170748906423345981571367698432000000000000000000000 : Int) = (6817928685793709117330000353742259589651354988185266383759131718973585160402088266378186401981442180750908914368955283774641979810636095371305398070520030735969824346699202663 : Int) * 72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P03LogY) * q11EdgeS004G020082P03LogP6) / ((1 : Rat) - (q11EdgeS004G020082P03LogY ^ 2))))) + ((q11EdgeS004G020082P03LogK : Rat) * L2.lo)) = N3.frac (6817928685793709117330000353742259589651354988185266383759131718973585160402088266378186401981442180750908914368955283774641979810636095371305398070520030735969824346699202663) (6897204151262543865846868176255761474780146306452084470309150490895422999972395941075750140411518230917106489519745805085212170748906423345981571367698432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1314953225475322399395317389961011153487103035169872895552525051843847103203464553874444687133117843727661064428119450420551170391855509412079267668810136551424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17711383406663318410284355967405323377235919900295541776172060866940128137519239051170745293042553966562767187235052753576028490691288536 : Int) * 1314953225475322399395317389961011153487103035169872895552525051843847103203464553874444687133117843727661064428119450420551170391855509412079267668810136551424 + (1759241384028315548284666578954626650065772215604972779463543487713257852965095838924687075571522331612917997475815788073372373119506945423639425385183 : Int) * 44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095) * (72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320 : Int) = (-28769009198842039301080612586634714867393382673177360113647216499845802179373544088864300924414773120166475157243020809424268744348285705145091426844145243939351 : Int) * 44524655939337693078418056179345399491676674263419805094119142354091046733978625687427711586749965574187190560174687265851101849616395095 * 1314953225475322399395317389961011153487103035169872895552525051843847103203464553874444687133117843727661064428119450420551170391855509412079267668810136551424 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P03LogY) * q11EdgeS004G020082P03LogP6) / ((1 : Rat) - (q11EdgeS004G020082P03LogY ^ 2))))) = N3.frac (-28769009198842039301080612586634714867393382673177360113647216499845802179373544088864300924414773120166475157243020809424268744348285705145091426844145243939351) (72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (738656629153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-28769009198842039301080612586634714867393382673177360113647216499845802179373544088864300924414773120166475157243020809424268744348285705145091426844145243939351 : Int) * 738656629153 + (1 : Int) * 72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320) * (72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320 : Int) = (-28769009198744128547224557520178706616663818922006899267481490828422858989184288666129531870058023019876318936279047768662376800999110337439661652979984059621911 : Int) * 72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320 * 738656629153 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P03LogY) * q11EdgeS004G020082P03LogP6) / ((1 : Rat) - (q11EdgeS004G020082P03LogY ^ 2))))) + ((q11EdgeS004G020082P03LogUp - q11EdgeS004G020082P03LogDown) / q11EdgeS004G020082P03LogDown)) = N3.frac (-28769009198744128547224557520178706616663818922006899267481490828422858989184288666129531870058023019876318936279047768662376800999110337439661652979984059621911) (72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G020082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6897204151262543865846868176255761474780146306452084470309150490895422999972395941075750140411518230917106489519745805085212170748906423345981571367698432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-28769009198744128547224557520178706616663818922006899267481490828422858989184288666129531870058023019876318936279047768662376800999110337439661652979984059621911 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320) * (6897204151262543865846868176255761474780146306452084470309150490895422999972395941075750140411518230917106489519745805085212170748906423345981571367698432000000000000000000000 : Int) = (6817928704258223181843722795660786944814164376470056021286245895369136160726184660401903759371341388255543925466824749212690471146240720157439583785966701527872244337579130777 : Int) * 72322427401142731966742456447855613441790666934343009255388877851411590676190550463094457792321481405021358543546569773130314371552053017664359721784557510328320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P03LogY) * q11EdgeS004G020082P03LogP6) / ((1 : Rat) - (q11EdgeS004G020082P03LogY ^ 2))))) + ((q11EdgeS004G020082P03LogUp - q11EdgeS004G020082P03LogDown) / q11EdgeS004G020082P03LogDown)) + ((q11EdgeS004G020082P03LogK : Rat) * L2.hi)) = N3.frac (6817928704258223181843722795660786944814164376470056021286245895369136160726184660401903759371341388255543925466824749212690471146240720157439583785966701527872244337579130777) (6897204151262543865846868176255761474780146306452084470309150490895422999972395941075750140411518230917106489519745805085212170748906423345981571367698432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6897204151262543865846868176255761474780146306452084470309150490895422999972395941075750140411518230917106489519745805085212170748906423345981571367698432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1086874000388 : Int) * 6897204151262543865846868176255761474780146306452084470309150490895422999972395941075750140411518230917106489519745805085212170748906423345981571367698432000000000000000000000 ≤ (6817928685793709117330000353742259589651354988185266383759131718973585160402088266378186401981442180750908914368955283774641979810636095371305398070520030735969824346699202663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2284245797844837753418305050474938490099866380979601111617235520836138385055139614344643711990802143197499813766339529606579241368710697596413361084741225456036092636443967488 rfl
  have hInt115 : (6817928685793709117330000353742259589651354988185266383759131718973585160402088266378186401981442180750908914368955283774641979810636095371305398070520030735969824346699202663 : Int) * 1099511627776 < ((1086874000388 : Int)+1) * 6897204151262543865846868176255761474780146306452084470309150490895422999972395941075750140411518230917106489519745805085212170748906423345981571367698432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4612958353417706112428563125780822984680279925472483358691914970059284614917256326731106428420716087719606675753406275478632929380195725749568210282957206543963907363556032511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P03LogY) * q11EdgeS004G020082P03LogP6) / ((1 : Rat) - (q11EdgeS004G020082P03LogY ^ 2))))) + ((q11EdgeS004G020082P03LogK : Rat) * L2.lo))) = N3.frac (1086874000388) 1099511627776 := root129_rdn_cert (1086874000388 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6897204151262543865846868176255761474780146306452084470309150490895422999972395941075750140411518230917106489519745805085212170748906423345981571367698432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1086874003332 : Int)-1) * 6897204151262543865846868176255761474780146306452084470309150490895422999972395941075750140411518230917106489519745805085212170748906423345981571367698432000000000000000000000 < (6817928704258223181843722795660786944814164376470056021286245895369136160726184660401903759371341388255543925466824749212690471146240720157439583785966701527872244337579130777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5760343798507080568986890977613546222353165511669328416265217626378579215643235002725200824886284671131381946510104757058834031093221200723704975272880613382028927826449661951 rfl
  have hInt119 : (6817928704258223181843722795660786944814164376470056021286245895369136160726184660401903759371341388255543925466824749212690471146240720157439583785966701527872244337579130777 : Int) * 1099511627776 ≤ (1086874003332 : Int) * 6897204151262543865846868176255761474780146306452084470309150490895422999972395941075750140411518230917106489519745805085212170748906423345981571367698432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1136860352755463296859977198642215252426980794782756054043932864516843784329160938350549315525233559785724543009641048026378139655685222622276596094817818617971072173550338048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P03LogY) * q11EdgeS004G020082P03LogP6) / ((1 : Rat) - (q11EdgeS004G020082P03LogY ^ 2))))) + ((q11EdgeS004G020082P03LogUp - q11EdgeS004G020082P03LogDown) / q11EdgeS004G020082P03LogDown)) + ((q11EdgeS004G020082P03LogK : Rat) * L2.hi))) = N3.frac (1086874003332) 1099511627776 := root129_rup_cert (1086874003332 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G020082P03LogPositive.lo = N3.frac (271718500097) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G020082P03LogPositive.hi = N3.frac (271718500833) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1086874000388 : Int) * 274877906944 = (271718500097 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P03LogY) * q11EdgeS004G020082P03LogP6) / ((1 : Rat) - (q11EdgeS004G020082P03LogY ^ 2))))) + ((q11EdgeS004G020082P03LogK : Rat) * L2.lo))) = q11EdgeS004G020082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1086874003332 : Int) * 274877906944 = (271718500833 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G020082P03LogY * q11EdgeS004G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P03LogY) * q11EdgeS004G020082P03LogP6) / ((1 : Rat) - (q11EdgeS004G020082P03LogY ^ 2))))) + ((q11EdgeS004G020082P03LogUp - q11EdgeS004G020082P03LogDown) / q11EdgeS004G020082P03LogDown)) + ((q11EdgeS004G020082P03LogK : Rat) * L2.hi))) = q11EdgeS004G020082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G020082P03LogValue : QI := ⟨((271718500097 : Rat) / 274877906944), ((271718500833 : Rat) / 274877906944)⟩
theorem q11EdgeS004G020082P03LogValue_exact : logI q11EdgeS004G020082P03LogArgument = q11EdgeS004G020082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082P03LogArgument q11EdgeS004G020082P03LogK q11EdgeS004G020082P03LogPositive q11EdgeS004G020082P03LogValue q11EdgeS004G020082P03LogK_exact q11EdgeS004G020082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P03LogArgument = N3.frac (5567687796862557228412298948528819563491681) (2071915837095456147459742401655958626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2071915837095456147459742401655958626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2071915837095456147459742401655958626562499 rfl
  have hInt7 : (0 : Int) * 2071915837095456147459742401655958626562500 < (5567687796862557228412298948528819563491681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5567687796862557228412298948528819563491680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P03LogPositive.lo = N3.frac (271718500097) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G020082P03LogPositive.hi = N3.frac (271718500833) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G020082P03LogValue.lo = N3.frac (271718500097) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G020082P03LogValue.hi = N3.frac (271718500833) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (271718500097 : Int) * 274877906944 = (271718500097 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G020082P03LogPositive.lo = q11EdgeS004G020082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271718500833 : Int) * 274877906944 = (271718500833 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G020082P03LogPositive.hi = q11EdgeS004G020082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082P03AtanMagnitude : Rat := ((693305137532816054597 : Rat) / 371429621462500000000)
def q11EdgeS004G020082P03AtanReduced : Rat := ((371429621462500000000 : Rat) / 693305137532816054597)
def q11EdgeS004G020082P03AtanRatio : Rat := ((49554105392183945403 : Rat) / 1758039896528132109194)
def q11EdgeS004G020082P03AtanDown : Rat := ((15496040559 : Rat) / 549755813888)
def q11EdgeS004G020082P03AtanUp : Rat := ((30992081119 : Rat) / 1099511627776)
def q11EdgeS004G020082P03AtanIndex : Nat := 2
theorem q11EdgeS004G020082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082P03AtanArgument = q11EdgeS004G020082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082P03AtanArgument = N3.frac (693305137532816054597) (371429621462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (371429621462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371429621462499999999 rfl
  have hInt5 : (0 : Int) * 371429621462500000000 ≤ (693305137532816054597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 693305137532816054597 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082P03AtanMagnitude = N3.frac (693305137532816054597) (371429621462500000000) := rfl
  have hInt8 : (371429621462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (371429621462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (693305137532816054597 : Int) * 371429621462500000000 = (693305137532816054597 : Int) * 371429621462500000000 := rfl
  have hBridge11 : q11EdgeS004G020082P03AtanArgument = q11EdgeS004G020082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082P03AtanMagnitude = q11EdgeS004G020082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G020082P03AtanMagnitude = N3.frac (693305137532816054597) (371429621462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (371429621462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371429621462499999999 rfl
  have hInt5 : (1 : Int) * 371429621462500000000 < (693305137532816054597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321875516070316054596 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (371429621462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (693305137532816054597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (693305137532816054597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 371429621462500000000 * (693305137532816054597 : Int) = (371429621462500000000 : Int) * 1 * (693305137532816054597 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082P03AtanMagnitude) = N3.frac (371429621462500000000) (693305137532816054597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082P03AtanReduced = N3.frac (371429621462500000000) (693305137532816054597) := rfl
  have hInt14 : (693305137532816054597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (693305137532816054597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (371429621462500000000 : Int) * 693305137532816054597 = (371429621462500000000 : Int) * 693305137532816054597 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082P03AtanMagnitude) = q11EdgeS004G020082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082P03AtanIndex_exact : atIdx q11EdgeS004G020082P03AtanReduced = q11EdgeS004G020082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G020082P03AtanReduced = N3.frac (371429621462500000000) (693305137532816054597) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (693305137532816054597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 693305137532816054596 rfl
  have hInt12 : (1 : Int) * 693305137532816054597 ≤ (371429621462500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2278131834167183945403 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (693305137532816054597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 693305137532816054596 rfl
  have hInt24 : (3 : Int) * 693305137532816054597 ≤ (371429621462500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891521559101551836209 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (693305137532816054597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 693305137532816054596 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (371429621462500000000 : Int) * 8 < (5 : Int) * 693305137532816054597 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495088715964080272984 rfl
  have hBridge37 : q11EdgeS004G020082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G020082P03AtanIndex]
theorem q11EdgeS004G020082P03AtanRatio_exact : (q11EdgeS004G020082P03AtanReduced - (q11EdgeS004G020082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082P03AtanReduced * ((q11EdgeS004G020082P03AtanIndex : Rat) / 4)) = q11EdgeS004G020082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G020082P03AtanReduced = N3.frac (371429621462500000000) (693305137532816054597) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G020082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G020082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G020082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (693305137532816054597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1386610275065632109194 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((371429621462500000000 : Int) * 2 - (1 : Int) * 693305137532816054597) * (1386610275065632109194 : Int) = (49554105392183945403 : Int) * 693305137532816054597 * 2 := rfl
  have hBridge16 : (q11EdgeS004G020082P03AtanReduced - ((q11EdgeS004G020082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (49554105392183945403) (1386610275065632109194) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (693305137532816054597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (693305137532816054597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (371429621462500000000 : Int) * (1 : Int) * (693305137532816054597 : Int) = (185714810731250000000 : Int) * 693305137532816054597 * 2 := rfl
  have hBridge22 : (q11EdgeS004G020082P03AtanReduced * ((q11EdgeS004G020082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (185714810731250000000) (693305137532816054597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (693305137532816054597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (693305137532816054597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 693305137532816054597 + (185714810731250000000 : Int) * 1) * (693305137532816054597 : Int) = (879019948264066054597 : Int) * 1 * 693305137532816054597 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082P03AtanReduced * ((q11EdgeS004G020082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (879019948264066054597) (693305137532816054597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1386610275065632109194 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (693305137532816054597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1758039896528132109194 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (879019948264066054597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (49554105392183945403 : Int) * 693305137532816054597 * (1758039896528132109194 : Int) = (49554105392183945403 : Int) * 1386610275065632109194 * (879019948264066054597 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P03AtanReduced - ((q11EdgeS004G020082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P03AtanReduced * ((q11EdgeS004G020082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (49554105392183945403) (1758039896528132109194) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082P03AtanRatio = N3.frac (49554105392183945403) (1758039896528132109194) := rfl
  have hInt35 : (1758039896528132109194 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1758039896528132109194 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (49554105392183945403 : Int) * 1758039896528132109194 = (49554105392183945403 : Int) * 1758039896528132109194 := rfl
  have hBridge38 : ((q11EdgeS004G020082P03AtanReduced - ((q11EdgeS004G020082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P03AtanReduced * ((q11EdgeS004G020082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082P03AtanDown_exact : rdn q11EdgeS004G020082P03AtanRatio = q11EdgeS004G020082P03AtanDown := by
  have hBridge1 : q11EdgeS004G020082P03AtanRatio = N3.frac (49554105392183945403) (1758039896528132109194) := rfl
  have hInt2 : 0 < (1758039896528132109194 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30992081118 : Int) * 1758039896528132109194 ≤ (49554105392183945403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 863431780505560714836 rfl
  have hInt4 : (49554105392183945403 : Int) * 1099511627776 < ((30992081118 : Int)+1) * 1758039896528132109194 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894608116022571394357 rfl
  have hBridge5 : (rdn q11EdgeS004G020082P03AtanRatio) = N3.frac (30992081118) 1099511627776 := root129_rdn_cert (30992081118 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30992081118 : Int) * 549755813888 = (15496040559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082P03AtanRatio) = q11EdgeS004G020082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082P03AtanUp_exact : rup q11EdgeS004G020082P03AtanRatio = q11EdgeS004G020082P03AtanUp := by
  have hBridge1 : q11EdgeS004G020082P03AtanRatio = N3.frac (49554105392183945403) (1758039896528132109194) := rfl
  have hInt2 : 0 < (1758039896528132109194 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30992081119 : Int)-1) * 1758039896528132109194 < (49554105392183945403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 863431780505560714835 rfl
  have hInt4 : (49554105392183945403 : Int) * 1099511627776 ≤ (30992081119 : Int) * 1758039896528132109194 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 894608116022571394358 rfl
  have hBridge5 : (rup q11EdgeS004G020082P03AtanRatio) = N3.frac (30992081119) 1099511627776 := root129_rup_cert (30992081119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P03AtanUp = N3.frac (30992081119) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30992081119 : Int) * 1099511627776 = (30992081119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082P03AtanRatio) = q11EdgeS004G020082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082P03AtanH0 : Rat := ((970608432961060647282008146765137381680014082155071973581528330846364837719725942473010289660059475429194995033537839613 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G020082P03AtanH1 : Rat := ((3210793778839695528277763501755914012173472897678336906565854098276242492379508951886533426695401 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G020082P03AtanH2 : Rat := ((2124532241556065568226728173345647323300144196168026476261136940392103613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G020082P03AtanH3 : Rat := ((1004161868274816650278139628557796670385428889031 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G020082P03AtanH4 : Rat := ((3322384858483174673149655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G020082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P03AtanP1 : Rat := ((240127273006173032481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G020082P03AtanP2 : Rat := ((57661107241381155911644014956011481015361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G020082P03AtanP3 : Rat := ((13846004440389353610542376440902155563342616699069738312940641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G020082P03AtanP4 : Rat := ((3324803288302058375874838613817752989043859495867306723724947231291945719517960321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G020082P03AtanP5 : Rat := ((798375946901930196777258199344590629800430862753573715224225150390578985060646886924207917724402186401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G020082P03AtanP6 : Rat := ((191711838963281697240751146251807671622007728167459233504844432544211602625139030484224791956023732237019924775960789490881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G020082P03AtanH6_exact : hsum (-q11EdgeS004G020082P03AtanDown ^ 2) 6 0 = q11EdgeS004G020082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge8 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (-240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082P03AtanH5_exact : hsum (-q11EdgeS004G020082P03AtanDown ^ 2) 5 1 = q11EdgeS004G020082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge8 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (-240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-240127273006173032481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH6)) = q11EdgeS004G020082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P03AtanDown ^ 2) 5 0 q11EdgeS004G020082P03AtanH6 q11EdgeS004G020082P03AtanH5 q11EdgeS004G020082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cc76cd4dfaf8571b : q11EdgeS004G020082P03AtanH4 = N3.frac (3322384858483174673149655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanH4_exact : hsum (-q11EdgeS004G020082P03AtanDown ^ 2) 4 2 = q11EdgeS004G020082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge8 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (-240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P03AtanH4 = N3.frac (3322384858483174673149655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cc76cd4dfaf8571b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-240127273006173032481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-240127273006173032481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH5) = N3.frac (-240127273006173032481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-240127273006173032481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322384858483174673149655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH5)) = N3.frac (3322384858483174673149655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322384858483174673149655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322384858483174673149655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH5)) = q11EdgeS004G020082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P03AtanDown ^ 2) 4 1 q11EdgeS004G020082P03AtanH5 q11EdgeS004G020082P03AtanH4 q11EdgeS004G020082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_84b293d6c48ae85f : q11EdgeS004G020082P03AtanH3 = N3.frac (1004161868274816650278139628557796670385428889031) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanH3_exact : hsum (-q11EdgeS004G020082P03AtanDown ^ 2) 3 3 = q11EdgeS004G020082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge8 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (-240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P03AtanH3 = N3.frac (1004161868274816650278139628557796670385428889031) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_84b293d6c48ae85f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P03AtanH4 = N3.frac (3322384858483174673149655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cc76cd4dfaf8571b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-240127273006173032481 : Int) * (3322384858483174673149655 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-88643912882729426699099133521129375432104895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH4) = N3.frac (-88643912882729426699099133521129375432104895) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-88643912882729426699099133521129375432104895 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004161868274816650278139628557796670385428889031 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH4)) = N3.frac (1004161868274816650278139628557796670385428889031) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004161868274816650278139628557796670385428889031 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004161868274816650278139628557796670385428889031 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH4)) = q11EdgeS004G020082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P03AtanDown ^ 2) 3 2 q11EdgeS004G020082P03AtanH4 q11EdgeS004G020082P03AtanH3 q11EdgeS004G020082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_10d35e2eb0798021 : q11EdgeS004G020082P03AtanH2 = N3.frac (2124532241556065568226728173345647323300144196168026476261136940392103613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanH2_exact : hsum (-q11EdgeS004G020082P03AtanDown ^ 2) 2 4 = q11EdgeS004G020082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge8 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (-240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P03AtanH2 = N3.frac (2124532241556065568226728173345647323300144196168026476261136940392103613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_10d35e2eb0798021
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P03AtanH3 = N3.frac (1004161868274816650278139628557796670385428889031) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_84b293d6c48ae85f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-240127273006173032481 : Int) * (1004161868274816650278139628557796670385428889031 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-241126651085615660635326447135303210959473452090516545784104107615911 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH3) = N3.frac (-241126651085615660635326447135303210959473452090516545784104107615911) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-241126651085615660635326447135303210959473452090516545784104107615911 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124532241556065568226728173345647323300144196168026476261136940392103613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH3)) = N3.frac (2124532241556065568226728173345647323300144196168026476261136940392103613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124532241556065568226728173345647323300144196168026476261136940392103613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124532241556065568226728173345647323300144196168026476261136940392103613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH3)) = q11EdgeS004G020082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P03AtanDown ^ 2) 2 3 q11EdgeS004G020082P03AtanH3 q11EdgeS004G020082P03AtanH2 q11EdgeS004G020082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_96da5bc29753c20f : q11EdgeS004G020082P03AtanH1 = N3.frac (3210793778839695528277763501755914012173472897678336906565854098276242492379508951886533426695401) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanH1_exact : hsum (-q11EdgeS004G020082P03AtanDown ^ 2) 1 5 = q11EdgeS004G020082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge8 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (-240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P03AtanH1 = N3.frac (3210793778839695528277763501755914012173472897678336906565854098276242492379508951886533426695401) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_96da5bc29753c20f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P03AtanH2 = N3.frac (2124532241556065568226728173345647323300144196168026476261136940392103613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_10d35e2eb0798021
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-240127273006173032481 : Int) * (2124532241556065568226728173345647323300144196168026476261136940392103613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-510158133578550108041537012712990892750233465699307745771314912547547365094166765478966453853 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH2) = N3.frac (-510158133578550108041537012712990892750233465699307745771314912547547365094166765478966453853) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-510158133578550108041537012712990892750233465699307745771314912547547365094166765478966453853 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210793778839695528277763501755914012173472897678336906565854098276242492379508951886533426695401 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH2)) = N3.frac (3210793778839695528277763501755914012173472897678336906565854098276242492379508951886533426695401) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210793778839695528277763501755914012173472897678336906565854098276242492379508951886533426695401 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210793778839695528277763501755914012173472897678336906565854098276242492379508951886533426695401 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH2)) = q11EdgeS004G020082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P03AtanDown ^ 2) 1 4 q11EdgeS004G020082P03AtanH2 q11EdgeS004G020082P03AtanH1 q11EdgeS004G020082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a51253bbe7a2e257 : q11EdgeS004G020082P03AtanH0 = N3.frac (970608432961060647282008146765137381680014082155071973581528330846364837719725942473010289660059475429194995033537839613) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanH0_exact : hsum (-q11EdgeS004G020082P03AtanDown ^ 2) 0 6 = q11EdgeS004G020082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge8 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (-240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P03AtanH0 = N3.frac (970608432961060647282008146765137381680014082155071973581528330846364837719725942473010289660059475429194995033537839613) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a51253bbe7a2e257
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P03AtanH1 = N3.frac (3210793778839695528277763501755914012173472897678336906565854098276242492379508951886533426695401) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_96da5bc29753c20f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-240127273006173032481 : Int) * (3210793778839695528277763501755914012173472897678336906565854098276242492379508951886533426695401 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-256999718099320508547401302401262477150693469196632316717618634249746729965326992237230860304845960280318647622106627 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH1) = N3.frac (-256999718099320508547401302401262477150693469196632316717618634249746729965326992237230860304845960280318647622106627) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-256999718099320508547401302401262477150693469196632316717618634249746729965326992237230860304845960280318647622106627 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970608432961060647282008146765137381680014082155071973581528330846364837719725942473010289660059475429194995033537839613 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH1)) = N3.frac (970608432961060647282008146765137381680014082155071973581528330846364837719725942473010289660059475429194995033537839613) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970608432961060647282008146765137381680014082155071973581528330846364837719725942473010289660059475429194995033537839613 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970608432961060647282008146765137381680014082155071973581528330846364837719725942473010289660059475429194995033537839613 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P03AtanDown ^ 2)) * q11EdgeS004G020082P03AtanH1)) = q11EdgeS004G020082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P03AtanDown ^ 2) 0 5 q11EdgeS004G020082P03AtanH1 q11EdgeS004G020082P03AtanH0 q11EdgeS004G020082P03AtanH1_exact hBridge33
theorem q11EdgeS004G020082P03AtanP0_exact : (q11EdgeS004G020082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G020082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0919d119b7f7814e : q11EdgeS004G020082P03AtanP1 = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanP1_exact : (q11EdgeS004G020082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G020082P03AtanP1 = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0919d119b7f7814e
  have hBridge2 : q11EdgeS004G020082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge10 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (240127273006173032481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P03AtanP0 * (q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240127273006173032481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (240127273006173032481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P03AtanP0 * (q11EdgeS004G020082P03AtanDown ^ 2)) = q11EdgeS004G020082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P03AtanDown ^ 2) 0 q11EdgeS004G020082P03AtanP0 q11EdgeS004G020082P03AtanP1 q11EdgeS004G020082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dae990a6f320f5cd : q11EdgeS004G020082P03AtanP2 = N3.frac (57661107241381155911644014956011481015361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanP2_exact : (q11EdgeS004G020082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G020082P03AtanP2 = N3.frac (57661107241381155911644014956011481015361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dae990a6f320f5cd
  have hBridge2 : q11EdgeS004G020082P03AtanP1 = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0919d119b7f7814e
  have hBridge3 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge10 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (240127273006173032481 : Int) * (240127273006173032481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (57661107241381155911644014956011481015361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P03AtanP1 * (q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (57661107241381155911644014956011481015361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57661107241381155911644014956011481015361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (57661107241381155911644014956011481015361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P03AtanP1 * (q11EdgeS004G020082P03AtanDown ^ 2)) = q11EdgeS004G020082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P03AtanDown ^ 2) 1 q11EdgeS004G020082P03AtanP1 q11EdgeS004G020082P03AtanP2 q11EdgeS004G020082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9a0d273728eb4e88 : q11EdgeS004G020082P03AtanP3 = N3.frac (13846004440389353610542376440902155563342616699069738312940641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanP3_exact : (q11EdgeS004G020082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G020082P03AtanP3 = N3.frac (13846004440389353610542376440902155563342616699069738312940641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9a0d273728eb4e88
  have hBridge2 : q11EdgeS004G020082P03AtanP2 = N3.frac (57661107241381155911644014956011481015361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dae990a6f320f5cd
  have hBridge3 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge10 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57661107241381155911644014956011481015361 : Int) * (240127273006173032481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13846004440389353610542376440902155563342616699069738312940641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P03AtanP2 * (q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (13846004440389353610542376440902155563342616699069738312940641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13846004440389353610542376440902155563342616699069738312940641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13846004440389353610542376440902155563342616699069738312940641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P03AtanP2 * (q11EdgeS004G020082P03AtanDown ^ 2)) = q11EdgeS004G020082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P03AtanDown ^ 2) 2 q11EdgeS004G020082P03AtanP2 q11EdgeS004G020082P03AtanP3 q11EdgeS004G020082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_18bf8f21bbc87703 : q11EdgeS004G020082P03AtanP4 = N3.frac (3324803288302058375874838613817752989043859495867306723724947231291945719517960321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanP4_exact : (q11EdgeS004G020082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G020082P03AtanP4 = N3.frac (3324803288302058375874838613817752989043859495867306723724947231291945719517960321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_18bf8f21bbc87703
  have hBridge2 : q11EdgeS004G020082P03AtanP3 = N3.frac (13846004440389353610542376440902155563342616699069738312940641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9a0d273728eb4e88
  have hBridge3 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge10 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13846004440389353610542376440902155563342616699069738312940641 : Int) * (240127273006173032481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3324803288302058375874838613817752989043859495867306723724947231291945719517960321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P03AtanP3 * (q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (3324803288302058375874838613817752989043859495867306723724947231291945719517960321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3324803288302058375874838613817752989043859495867306723724947231291945719517960321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3324803288302058375874838613817752989043859495867306723724947231291945719517960321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P03AtanP3 * (q11EdgeS004G020082P03AtanDown ^ 2)) = q11EdgeS004G020082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P03AtanDown ^ 2) 3 q11EdgeS004G020082P03AtanP3 q11EdgeS004G020082P03AtanP4 q11EdgeS004G020082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ef74e68fb4f4cf36 : q11EdgeS004G020082P03AtanP5 = N3.frac (798375946901930196777258199344590629800430862753573715224225150390578985060646886924207917724402186401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanP5_exact : (q11EdgeS004G020082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G020082P03AtanP5 = N3.frac (798375946901930196777258199344590629800430862753573715224225150390578985060646886924207917724402186401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ef74e68fb4f4cf36
  have hBridge2 : q11EdgeS004G020082P03AtanP4 = N3.frac (3324803288302058375874838613817752989043859495867306723724947231291945719517960321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_18bf8f21bbc87703
  have hBridge3 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge10 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3324803288302058375874838613817752989043859495867306723724947231291945719517960321 : Int) * (240127273006173032481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (798375946901930196777258199344590629800430862753573715224225150390578985060646886924207917724402186401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P03AtanP4 * (q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (798375946901930196777258199344590629800430862753573715224225150390578985060646886924207917724402186401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (798375946901930196777258199344590629800430862753573715224225150390578985060646886924207917724402186401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (798375946901930196777258199344590629800430862753573715224225150390578985060646886924207917724402186401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P03AtanP4 * (q11EdgeS004G020082P03AtanDown ^ 2)) = q11EdgeS004G020082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P03AtanDown ^ 2) 4 q11EdgeS004G020082P03AtanP4 q11EdgeS004G020082P03AtanP5 q11EdgeS004G020082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6434dc12331ce96f : q11EdgeS004G020082P03AtanP6 = N3.frac (191711838963281697240751146251807671622007728167459233504844432544211602625139030484224791956023732237019924775960789490881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanP6_exact : (q11EdgeS004G020082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G020082P03AtanP6 = N3.frac (191711838963281697240751146251807671622007728167459233504844432544211602625139030484224791956023732237019924775960789490881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6434dc12331ce96f
  have hBridge2 : q11EdgeS004G020082P03AtanP5 = N3.frac (798375946901930196777258199344590629800430862753573715224225150390578985060646886924207917724402186401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ef74e68fb4f4cf36
  have hBridge3 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15496040559 : Int) * (15496040559 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (240127273006173032481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P03AtanDown ^ 2) = (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanDown) := pow_two q11EdgeS004G020082P03AtanDown
  have hBridge10 : (q11EdgeS004G020082P03AtanDown ^ 2) = N3.frac (240127273006173032481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (798375946901930196777258199344590629800430862753573715224225150390578985060646886924207917724402186401 : Int) * (240127273006173032481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (191711838963281697240751146251807671622007728167459233504844432544211602625139030484224791956023732237019924775960789490881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P03AtanP5 * (q11EdgeS004G020082P03AtanDown ^ 2)) = N3.frac (191711838963281697240751146251807671622007728167459233504844432544211602625139030484224791956023732237019924775960789490881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (191711838963281697240751146251807671622007728167459233504844432544211602625139030484224791956023732237019924775960789490881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (191711838963281697240751146251807671622007728167459233504844432544211602625139030484224791956023732237019924775960789490881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P03AtanP5 * (q11EdgeS004G020082P03AtanDown ^ 2)) = q11EdgeS004G020082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P03AtanDown ^ 2) 5 q11EdgeS004G020082P03AtanP5 q11EdgeS004G020082P03AtanP6 q11EdgeS004G020082P03AtanP5_exact hBridge19
def q11EdgeS004G020082P03AtanSeries : QI := ⟨((59094602921560183988212119695003044740983257040469435966396369210580947831259588818742906266240697733181944681782322022454882494949042890881957158457094609 : Rat) / (5005 * 2 ^ 507)), ((59094602923467453460022509210697752826318616953068671014587020935555885978972417177491964871534342084269079416531619070714843182667561306172517839100268079 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G020082P03AtanShifted : QI := ⟨((98361373624899655793052137415053858355509893153592462949055794071413341795780812120215282540812538920968980362298258099344440929899493472339198390861731469030748588261121 : Rat) / (477313995361328125 * 2 ^ 507)), ((19672274725016309436845051477356194271141281642802974175677452173759749031886558773774619423213440383412690132340804045396405594981020186838100024086743142259779867263027 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G020082P03AtanPositive : QI := ⟨((43156970550755437877534746232782147897178577335962017572065012905104772328206490414074246537343979732382331639571774878242454038970075992109121579587885069935003443642317 : Rat) / (95462799072265625 * 2 ^ 507)), ((215784852753959080779846809631275071117645554964879842820713922279967708563727638976336246337353308981443064948197934267051773002432796391842779523080999215492478835441919 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G020082P03AtanValue : QI := ⟨((296584752937 : Rat) / 274877906944), ((593169505875 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_83da3de89196894f : q11EdgeS004G020082P03AtanSeries.lo = N3.frac (59094602921560183988212119695003044740983257040469435966396369210580947831259588818742906266240697733181944681782322022454882494949042890881957158457094609) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15d43e33e130eb16 : q11EdgeS004G020082P03AtanSeries.hi = N3.frac (59094602923467453460022509210697752826318616953068671014587020935555885978972417177491964871534342084269079416531619070714843182667561306172517839100268079) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanSeries_exact : atser q11EdgeS004G020082P03AtanRatio = q11EdgeS004G020082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082P03AtanRatio q11EdgeS004G020082P03AtanDown q11EdgeS004G020082P03AtanUp q11EdgeS004G020082P03AtanH0 q11EdgeS004G020082P03AtanP6 q11EdgeS004G020082P03AtanSeries
    q11EdgeS004G020082P03AtanDown_exact q11EdgeS004G020082P03AtanUp_exact q11EdgeS004G020082P03AtanH0_exact q11EdgeS004G020082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P03AtanDown = N3.frac (15496040559) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G020082P03AtanUp = N3.frac (30992081119) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082P03AtanH0 = N3.frac (970608432961060647282008146765137381680014082155071973581528330846364837719725942473010289660059475429194995033537839613) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a51253bbe7a2e257
  have hBridge7 : q11EdgeS004G020082P03AtanP6 = N3.frac (191711838963281697240751146251807671622007728167459233504844432544211602625139030484224791956023732237019924775960789490881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6434dc12331ce96f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15496040559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15496040559 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G020082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (15496040559 : Int) * (970608432961060647282008146765137381680014082155071973581528330846364837719725942473010289660059475429194995033537839613 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (15040587644072028257940791353240993513720561776766153430183539508002840323016326278926268211396619953603069575759505927904284863667 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanH0) = N3.frac (15040587644072028257940791353240993513720561776766153430183539508002840323016326278926268211396619953603069575759505927904284863667) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15496040559 : Int) * (191711838963281697240751146251807671622007728167459233504844432544211602625139030484224791956023732237019924775960789490881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2970774432215489692185038149943752506521985072694395026370121049690442554957545289397484785823880699111416555619417382144352936642479 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanP6) = N3.frac (2970774432215489692185038149943752506521985072694395026370121049690442554957545289397484785823880699111416555619417382144352936642479) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2970774432215489692185038149943752506521985072694395026370121049690442554957545289397484785823880699111416555619417382144352936642479 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2970774432215489692185038149943752506521985072694395026370121049690442554957545289397484785823880699111416555619417382144352936642479 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanP6) / (13 : Rat)) = N3.frac (2970774432215489692185038149943752506521985072694395026370121049690442554957545289397484785823880699111416555619417382144352936642479) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((15040587644072028257940791353240993513720561776766153430183539508002840323016326278926268211396619953603069575759505927904284863667 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2970774432215489692185038149943752506521985072694395026370121049690442554957545289397484785823880699111416555619417382144352936642479 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (59094602921560183988212119695003044740983257040469435966396369210580947831259588818742906266240697733181944681782322022454882494949042890881957158457094609 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanH0) - ((q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanP6) / (13 : Rat))) = N3.frac (59094602921560183988212119695003044740983257040469435966396369210580947831259588818742906266240697733181944681782322022454882494949042890881957158457094609) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((15040587644072028257940791353240993513720561776766153430183539508002840323016326278926268211396619953603069575759505927904284863667 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2970774432215489692185038149943752506521985072694395026370121049690442554957545289397484785823880699111416555619417382144352936642479 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (59094602921560183990499616007808971803965736415926125396418297716555632001564582027004547033558007606018007966866710160770673242775994275133108919671803439 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanH0) + ((q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanP6) / (13 : Rat))) = N3.frac (59094602921560183990499616007808971803965736415926125396418297716555632001564582027004547033558007606018007966866710160770673242775994275133108919671803439) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30992081119 : Int) * 549755813888 - (15496040559 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G020082P03AtanUp - q11EdgeS004G020082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((59094602921560183990499616007808971803965736415926125396418297716555632001564582027004547033558007606018007966866710160770673242775994275133108919671803439 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (59094602923467453460022509210697752826318616953068671014587020935555885978972417177491964871534342084269079416531619070714843182667561306172517839100268079 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanH0) + ((q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P03AtanUp - q11EdgeS004G020082P03AtanDown)) = N3.frac (59094602923467453460022509210697752826318616953068671014587020935555885978972417177491964871534342084269079416531619070714843182667561306172517839100268079) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G020082P03AtanSeries.lo = N3.frac (59094602921560183988212119695003044740983257040469435966396369210580947831259588818742906266240697733181944681782322022454882494949042890881957158457094609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83da3de89196894f
  have hBridge52 : q11EdgeS004G020082P03AtanSeries.hi = N3.frac (59094602923467453460022509210697752826318616953068671014587020935555885978972417177491964871534342084269079416531619070714843182667561306172517839100268079) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15d43e33e130eb16
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (59094602921560183988212119695003044740983257040469435966396369210580947831259588818742906266240697733181944681782322022454882494949042890881957158457094609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (59094602921560183988212119695003044740983257040469435966396369210580947831259588818742906266240697733181944681782322022454882494949042890881957158457094609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanH0) - ((q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanP6) / (13 : Rat))) = q11EdgeS004G020082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (59094602923467453460022509210697752826318616953068671014587020935555885978972417177491964871534342084269079416531619070714843182667561306172517839100268079 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (59094602923467453460022509210697752826318616953068671014587020935555885978972417177491964871534342084269079416531619070714843182667561306172517839100268079 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanH0) + ((q11EdgeS004G020082P03AtanDown * q11EdgeS004G020082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P03AtanUp - q11EdgeS004G020082P03AtanDown)) = q11EdgeS004G020082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b5e31eef23963934 : q11EdgeS004G020082P03AtanShifted.lo = N3.frac (98361373624899655793052137415053858355509893153592462949055794071413341795780812120215282540812538920968980362298258099344440929899493472339198390861731469030748588261121) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f956daf4cab568de : q11EdgeS004G020082P03AtanShifted.hi = N3.frac (19672274725016309436845051477356194271141281642802974175677452173759749031886558773774619423213440383412690132340804045396405594981020186838100024086743142259779867263027) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanShifted_exact : atanS q11EdgeS004G020082P03AtanReduced = q11EdgeS004G020082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082P03AtanReduced q11EdgeS004G020082P03AtanRatio q11EdgeS004G020082P03AtanIndex q11EdgeS004G020082P03AtanSeries q11EdgeS004G020082P03AtanShifted
    q11EdgeS004G020082P03AtanIndex_exact q11EdgeS004G020082P03AtanRatio_exact q11EdgeS004G020082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082P03AtanSeries.lo = N3.frac (59094602921560183988212119695003044740983257040469435966396369210580947831259588818742906266240697733181944681782322022454882494949042890881957158457094609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83da3de89196894f
  have hBridge9 : q11EdgeS004G020082P03AtanSeries.hi = N3.frac (59094602923467453460022509210697752826318616953068671014587020935555885978972417177491964871534342084269079416531619070714843182667561306172517839100268079) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15d43e33e130eb16
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (59094602921560183988212119695003044740983257040469435966396369210580947831259588818742906266240697733181944681782322022454882494949042890881957158457094609 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (98361373624899655793052137415053858355509893153592462949055794071413341795780812120215282540812538920968980362298258099344440929899493472339198390861731469030748588261121 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G020082P03AtanSeries.lo) = N3.frac (98361373624899655793052137415053858355509893153592462949055794071413341795780812120215282540812538920968980362298258099344440929899493472339198390861731469030748588261121) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (59094602923467453460022509210697752826318616953068671014587020935555885978972417177491964871534342084269079416531619070714843182667561306172517839100268079 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (19672274725016309436845051477356194271141281642802974175677452173759749031886558773774619423213440383412690132340804045396405594981020186838100024086743142259779867263027 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G020082P03AtanSeries.hi) = N3.frac (19672274725016309436845051477356194271141281642802974175677452173759749031886558773774619423213440383412690132340804045396405594981020186838100024086743142259779867263027) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082P03AtanShifted.lo = N3.frac (98361373624899655793052137415053858355509893153592462949055794071413341795780812120215282540812538920968980362298258099344440929899493472339198390861731469030748588261121) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5e31eef23963934
  have hBridge21 : q11EdgeS004G020082P03AtanShifted.hi = N3.frac (19672274725016309436845051477356194271141281642802974175677452173759749031886558773774619423213440383412690132340804045396405594981020186838100024086743142259779867263027) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f956daf4cab568de
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (98361373624899655793052137415053858355509893153592462949055794071413341795780812120215282540812538920968980362298258099344440929899493472339198390861731469030748588261121 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (98361373624899655793052137415053858355509893153592462949055794071413341795780812120215282540812538920968980362298258099344440929899493472339198390861731469030748588261121 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G020082P03AtanSeries.lo) = q11EdgeS004G020082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (19672274725016309436845051477356194271141281642802974175677452173759749031886558773774619423213440383412690132340804045396405594981020186838100024086743142259779867263027 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (19672274725016309436845051477356194271141281642802974175677452173759749031886558773774619423213440383412690132340804045396405594981020186838100024086743142259779867263027 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G020082P03AtanSeries.hi) = q11EdgeS004G020082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5e1991379a511121 : q11EdgeS004G020082P03AtanPositive.lo = N3.frac (43156970550755437877534746232782147897178577335962017572065012905104772328206490414074246537343979732382331639571774878242454038970075992109121579587885069935003443642317) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_267708320bfd9316 : q11EdgeS004G020082P03AtanPositive.hi = N3.frac (215784852753959080779846809631275071117645554964879842820713922279967708563727638976336246337353308981443064948197934267051773002432796391842779523080999215492478835441919) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P03AtanPositive_exact : atanP q11EdgeS004G020082P03AtanMagnitude = q11EdgeS004G020082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082P03AtanMagnitude q11EdgeS004G020082P03AtanReduced q11EdgeS004G020082P03AtanShifted q11EdgeS004G020082P03AtanPositive
    q11EdgeS004G020082P03AtanReduced_exact q11EdgeS004G020082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P03AtanMagnitude = N3.frac (693305137532816054597) (371429621462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (371429621462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371429621462499999999 rfl
  have hInt7 : (1 : Int) * 371429621462500000000 < (693305137532816054597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321875516070316054596 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082P03AtanShifted.lo = N3.frac (98361373624899655793052137415053858355509893153592462949055794071413341795780812120215282540812538920968980362298258099344440929899493472339198390861731469030748588261121) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5e31eef23963934
  have hBridge24 : q11EdgeS004G020082P03AtanShifted.hi = N3.frac (19672274725016309436845051477356194271141281642802974175677452173759749031886558773774619423213440383412690132340804045396405594981020186838100024086743142259779867263027) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f956daf4cab568de
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (19672274725016309436845051477356194271141281642802974175677452173759749031886558773774619423213440383412690132340804045396405594981020186838100024086743142259779867263027 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (43156970550755437877534746232782147897178577335962017572065012905104772328206490414074246537343979732382331639571774878242454038970075992109121579587885069935003443642317 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P03AtanShifted.hi) = N3.frac (43156970550755437877534746232782147897178577335962017572065012905104772328206490414074246537343979732382331639571774878242454038970075992109121579587885069935003443642317) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (98361373624899655793052137415053858355509893153592462949055794071413341795780812120215282540812538920968980362298258099344440929899493472339198390861731469030748588261121 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (215784852753959080779846809631275071117645554964879842820713922279967708563727638976336246337353308981443064948197934267051773002432796391842779523080999215492478835441919 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P03AtanShifted.lo) = N3.frac (215784852753959080779846809631275071117645554964879842820713922279967708563727638976336246337353308981443064948197934267051773002432796391842779523080999215492478835441919) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082P03AtanPositive.lo = N3.frac (43156970550755437877534746232782147897178577335962017572065012905104772328206490414074246537343979732382331639571774878242454038970075992109121579587885069935003443642317) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e1991379a511121
  have hBridge46 : q11EdgeS004G020082P03AtanPositive.hi = N3.frac (215784852753959080779846809631275071117645554964879842820713922279967708563727638976336246337353308981443064948197934267051773002432796391842779523080999215492478835441919) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_267708320bfd9316
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (43156970550755437877534746232782147897178577335962017572065012905104772328206490414074246537343979732382331639571774878242454038970075992109121579587885069935003443642317 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (43156970550755437877534746232782147897178577335962017572065012905104772328206490414074246537343979732382331639571774878242454038970075992109121579587885069935003443642317 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P03AtanShifted.hi) = q11EdgeS004G020082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (215784852753959080779846809631275071117645554964879842820713922279967708563727638976336246337353308981443064948197934267051773002432796391842779523080999215492478835441919 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (215784852753959080779846809631275071117645554964879842820713922279967708563727638976336246337353308981443064948197934267051773002432796391842779523080999215492478835441919 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P03AtanShifted.lo) = q11EdgeS004G020082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082P03AtanValue_exact : atanI q11EdgeS004G020082P03AtanArgument = q11EdgeS004G020082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082P03AtanArgument q11EdgeS004G020082P03AtanMagnitude q11EdgeS004G020082P03AtanPositive q11EdgeS004G020082P03AtanValue
    q11EdgeS004G020082P03AtanMagnitude_exact q11EdgeS004G020082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P03AtanArgument = N3.frac (693305137532816054597) (371429621462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (371429621462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371429621462499999999 rfl
  have hInt7 : (0 : Int) * 371429621462500000000 ≤ (693305137532816054597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 693305137532816054597 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P03AtanPositive.lo = N3.frac (43156970550755437877534746232782147897178577335962017572065012905104772328206490414074246537343979732382331639571774878242454038970075992109121579587885069935003443642317) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e1991379a511121
  have hBridge10 : q11EdgeS004G020082P03AtanPositive.hi = N3.frac (215784852753959080779846809631275071117645554964879842820713922279967708563727638976336246337353308981443064948197934267051773002432796391842779523080999215492478835441919) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_267708320bfd9316
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1186339011748 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (43156970550755437877534746232782147897178577335962017572065012905104772328206490414074246537343979732382331639571774878242454038970075992109121579587885069935003443642317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11017891702285616541498742235310985700066086996241934820617565183301254291902750360333012445870729979214941729960082768417290102126211987348505957148834839329442986196992 rfl
  have hInt13 : (43156970550755437877534746232782147897178577335962017572065012905104772328206490414074246537343979732382331639571774878242454038970075992109121579587885069935003443642317 : Int) * 1099511627776 < ((1186339011748 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28980448123203128720747386750582895542229551286095807541110641108986708723247142577144445591461179948861688773112276009417505720657372954623928809903965160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS004G020082P03AtanPositive.lo) = N3.frac (1186339011748) 1099511627776 := root129_rdn_cert (1186339011748 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1186339011750 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (215784852753959080779846809631275071117645554964879842820713922279967708563727638976336246337353308981443064948197934267051773002432796391842779523080999215492478835441919 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 55089460070648647972994631117748036237268917772124353816321022015019848441917490228278925920787421876145720132258806440377277047755179971131523605978401841973199995142143 rfl
  have hInt17 : (215784852753959080779846809631275071117645554964879842820713922279967708563727638976336246337353308981443064948197934267051773002432796391842779523080999215492478835441919 : Int) * 1099511627776 ≤ (1186339011750 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 144902239056795078338236013811721369974209273639564357992320009446419966633831974459108364265872127764237432383102987448796702066162744738730650229285598158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS004G020082P03AtanPositive.hi) = N3.frac (1186339011750) 1099511627776 := root129_rup_cert (1186339011750 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082P03AtanValue.lo = N3.frac (296584752937) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G020082P03AtanValue.hi = N3.frac (593169505875) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1186339011748 : Int) * 274877906944 = (296584752937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082P03AtanPositive.lo) = q11EdgeS004G020082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1186339011750 : Int) * 549755813888 = (593169505875 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082P03AtanPositive.hi) = q11EdgeS004G020082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082P03 : EV := ⟨⟨((114863434069 : Rat) / 1099511627776), ((114863436199 : Rat) / 1099511627776)⟩, ⟨((271718500097 : Rat) / 549755813888), ((271718500833 : Rat) / 549755813888)⟩, ⟨((296584752937 : Rat) / 274877906944), ((593169505875 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G020082P03AtU_exact : edge q11EdgeS004G020082P03U q11EdgeS004G020082Y = q11EdgeS004G020082P03 := by
  refine q11Edge082_exact q11EdgeS004G020082P03U q11EdgeS004G020082Y q11EdgeS004G020082P03LogArgument q11EdgeS004G020082P03AtanArgument q11EdgeS004G020082P03LogValue q11EdgeS004G020082P03AtanValue q11EdgeS004G020082P03
    q11EdgeS004G020082P03LogArgument_exact q11EdgeS004G020082P03AtanArgument_exact q11EdgeS004G020082P03LogValue_exact q11EdgeS004G020082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P03U = N3.frac (2079915412598448163791) (1439415102427182451250) := rfl
  have hBridge5 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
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
  have hInt17 : 0 < (1439415102427182451250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1439415102427182451249 rfl
  have hInt18 : (0 : Int) * 1439415102427182451250 ≤ (2079915412598448163791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2079915412598448163791 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082P03LogValue.lo = N3.frac (271718500097) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G020082P03LogValue.hi = N3.frac (271718500833) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (271718500097 : Int) * (549755813888 : Int) = (271718500097 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.lo) = N3.frac (271718500097) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (271718500833 : Int) * (549755813888 : Int) = (271718500833 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.hi) = N3.frac (271718500833) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082P03AtanValue.lo = N3.frac (296584752937) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G020082P03AtanValue.hi = N3.frac (593169505875) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((271718500097 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-278037313791 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.lo) - (1 : Rat)) = N3.frac (-278037313791) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1439415102427182451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (791326821157534572741614632960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2079915412598448163791 : Int) * (-278037313791 : Int) * (791326821157534572741614632960000 : Int) = (-578294094231371966795606031141681 : Int) * 1439415102427182451250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.lo) - (1 : Rat))) = N3.frac (-578294094231371966795606031141681) (791326821157534572741614632960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2472896316117295539817545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (296584752937 : Int) * (2472896316117295539817545728 : Int) = (2065506797155106158319296875 : Int) * 1151532081941745961 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082P03AtanValue.lo) = N3.frac (2065506797155106158319296875) (2472896316117295539817545728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (791326821157534572741614632960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2472896316117295539817545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (791326821157534572741614632960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-578294094231371966795606031141681 : Int) * 2472896316117295539817545728 + (2065506797155106158319296875 : Int) * 791326821157534572741614632960000) * (791326821157534572741614632960000 : Int) = (82668080858262003866568968858319 : Int) * 791326821157534572741614632960000 * 2472896316117295539817545728 := rfl
  have hBridge57 : ((q11EdgeS004G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P03AtanValue.lo)) = N3.frac (82668080858262003866568968858319) (791326821157534572741614632960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((271718500833 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-278037313055 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.hi) - (1 : Rat)) = N3.frac (-278037313055) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1439415102427182451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (158265364231506914548322926592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2079915412598448163791 : Int) * (-278037313055 : Int) * (158265364231506914548322926592000 : Int) = (-115658818540110844624629636518301 : Int) * 1439415102427182451250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.hi) - (1 : Rat))) = N3.frac (-115658818540110844624629636518301) (158265364231506914548322926592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4945792632234591079635091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (593169505875 : Int) * (4945792632234591079635091456 : Int) = (4131013594317176622041015625 : Int) * 1151532081941745961 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082P03AtanValue.hi) = N3.frac (4131013594317176622041015625) (4945792632234591079635091456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (158265364231506914548322926592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4945792632234591079635091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (158265364231506914548322926592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-115658818540110844624629636518301 : Int) * 4945792632234591079635091456 + (4131013594317176622041015625 : Int) * 158265364231506914548322926592000) * (158265364231506914548322926592000 : Int) = (16533616478038807280682863481699 : Int) * 158265364231506914548322926592000 * 4945792632234591079635091456 := rfl
  have hBridge77 : ((q11EdgeS004G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P03AtanValue.hi)) = N3.frac (16533616478038807280682863481699) (158265364231506914548322926592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (791326821157534572741614632960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (114863434069 : Int) * 791326821157534572741614632960000 ≤ (82668080858262003866568968858319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525816350928315891973581694828544 rfl
  have hInt80 : (82668080858262003866568968858319 : Int) * 1099511627776 < ((114863434069 : Int)+1) * 791326821157534572741614632960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265510470229218680768032938131455 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P03AtanValue.lo))) = N3.frac (114863434069) 1099511627776 := root129_rdn_cert (114863434069 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (158265364231506914548322926592000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((114863436199 : Int)-1) * 158265364231506914548322926592000 < (16533616478038807280682863481699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33619368664046881090824698855423 rfl
  have hInt84 : (16533616478038807280682863481699 : Int) * 1099511627776 ≤ (114863436199 : Int) * 158265364231506914548322926592000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124645995567460033457498227736576 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P03AtanValue.hi))) = N3.frac (114863436199) 1099511627776 := root129_rup_cert (114863436199 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082P03.g.lo = N3.frac (114863434069) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (114863434069 : Int) * 1099511627776 = (114863434069 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P03AtanValue.lo))) = q11EdgeS004G020082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082P03.g.hi = N3.frac (114863436199) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (114863436199 : Int) * 1099511627776 = (114863436199 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P03AtanValue.hi))) = q11EdgeS004G020082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082P03.l.lo = N3.frac (271718500097) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (271718500097 : Int) * 549755813888 = (271718500097 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.lo) = q11EdgeS004G020082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082P03.l.hi = N3.frac (271718500833) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (271718500833 : Int) * 549755813888 = (271718500833 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P03LogValue.hi) = q11EdgeS004G020082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082P03.a.lo = N3.frac (296584752937) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (296584752937 : Int) * 274877906944 = (296584752937 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G020082P03AtanValue.lo = q11EdgeS004G020082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082P03.a.hi = N3.frac (593169505875) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (593169505875 : Int) * 549755813888 = (593169505875 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G020082P03AtanValue.hi = q11EdgeS004G020082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082P03_exact : edge (q11EdgeS004G020082X - pinnedEdge 3) q11EdgeS004G020082Y = q11EdgeS004G020082P03 := by
  rw [q11EdgeS004G020082P03U_exact]
  exact q11EdgeS004G020082P03AtU_exact

end Li2Lean.P0.Q11Data
end
