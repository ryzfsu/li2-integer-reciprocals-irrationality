/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G005.Coordinates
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
def q11EdgeS001G005082P02U : Rat := ((9528037472185589106581 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082P02LogArgument : Rat := ((90943294227259802124154482922945533777509561 : Rat) / 25060980355371287241296828628707514025000000)
def q11EdgeS001G005082P02AtanArgument : Rat := ((9528037472185589106581 : Rat) / 399745113650000000000)
theorem q11EdgeS001G005082P02U_exact : q11EdgeS001G005082X - pinnedEdge 2 = q11EdgeS001G005082P02U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 32 - (16 : Int) * 5006094321461720845000) * (5006094321461720845000 : Int) = (9528037472185589106581 : Int) * 5006094321461720845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G005082X - pinnedEdge 2) = N3.frac (9528037472185589106581) (5006094321461720845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082P02U = N3.frac (9528037472185589106581) (5006094321461720845000) := rfl
  have hInt9 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9528037472185589106581 : Int) * 5006094321461720845000 = (9528037472185589106581 : Int) * 5006094321461720845000 := rfl
  have hBridge12 : (q11EdgeS001G005082X - pinnedEdge 2) = q11EdgeS001G005082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082P02LogArgument_exact : q11EdgeS001G005082P02U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082P02LogArgument := by
  have hBridge1 : q11EdgeS001G005082P02U = N3.frac (9528037472185589106581) (5006094321461720845000) := rfl
  have hInt2 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9528037472185589106581 : Int) * (9528037472185589106581 : Int) * (25060980355371287241296828628707514025000000 : Int) = (90783498071372750707831982922945533777509561 : Int) * 5006094321461720845000 * 5006094321461720845000 := rfl
  have hBridge6 : (q11EdgeS001G005082P02U * q11EdgeS001G005082P02U) = N3.frac (90783498071372750707831982922945533777509561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02U ^ 2) = (q11EdgeS001G005082P02U * q11EdgeS001G005082P02U) := pow_two q11EdgeS001G005082P02U
  have hBridge8 : (q11EdgeS001G005082P02U ^ 2) = N3.frac (90783498071372750707831982922945533777509561) (25060980355371287241296828628707514025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt10 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79949022730000000 : Int) * (79949022730000000 : Int) * (1002439214214851489651873145148300561 : Int) = (6391846235482056652900000000000000 : Int) * 1001218864292344169 * 1001218864292344169 := rfl
  have hBridge14 : (q11EdgeS001G005082Y * q11EdgeS001G005082Y) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G005082Y ^ 2) = (q11EdgeS001G005082Y * q11EdgeS001G005082Y) := pow_two q11EdgeS001G005082Y
  have hBridge16 : (q11EdgeS001G005082Y ^ 2) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := hBridge15.trans hBridge14
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90783498071372750707831982922945533777509561 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 25060980355371287241296828628707514025000000) * (25060980355371287241296828628707514025000000 : Int) = (90943294227259802124154482922945533777509561 : Int) * 25060980355371287241296828628707514025000000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082P02U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (90943294227259802124154482922945533777509561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082P02LogArgument = N3.frac (90943294227259802124154482922945533777509561) (25060980355371287241296828628707514025000000) := rfl
  have hInt23 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90943294227259802124154482922945533777509561 : Int) * 25060980355371287241296828628707514025000000 = (90943294227259802124154482922945533777509561 : Int) * 25060980355371287241296828628707514025000000 := rfl
  have hBridge26 : ((q11EdgeS001G005082P02U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082P02AtanArgument_exact : q11EdgeS001G005082P02U / q11EdgeS001G005082Y = q11EdgeS001G005082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G005082P02U = N3.frac (9528037472185589106581) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9528037472185589106581 : Int) * 1001218864292344169 * (399745113650000000000 : Int) = (9528037472185589106581 : Int) * 5006094321461720845000 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082P02U / q11EdgeS001G005082Y) = N3.frac (9528037472185589106581) (399745113650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082P02AtanArgument = N3.frac (9528037472185589106581) (399745113650000000000) := rfl
  have hInt10 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9528037472185589106581 : Int) * 399745113650000000000 = (9528037472185589106581 : Int) * 399745113650000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082P02U / q11EdgeS001G005082Y) = q11EdgeS001G005082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082P02LogK : Int := 2
def q11EdgeS001G005082P02LogDown : Rat := ((997498981017 : Rat) / 1099511627776)
def q11EdgeS001G005082P02LogUp : Rat := ((498749490509 : Rat) / 549755813888)
def q11EdgeS001G005082P02LogY : Rat := ((-102012646759 : Rat) / 2097010608793)
theorem q11EdgeS001G005082P02LogK_exact : logRed q11EdgeS001G005082P02LogArgument = q11EdgeS001G005082P02LogK := by
  have hBridge1 : q11EdgeS001G005082P02LogArgument = N3.frac (90943294227259802124154482922945533777509561) (25060980355371287241296828628707514025000000) := rfl
  have hInt2 : (25060980355371287241296828628707514025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6451757116924674289024804347968415594571959 : Int) * 90943294227259802124154482922945533777509561 + (23412653353823885394097562180023500209266513 : Int) * 25060980355371287241296828628707514025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082P02LogArgument.num = (90943294227259802124154482922945533777509561 : Int) ∧ q11EdgeS001G005082P02LogArgument.den = (25060980355371287241296828628707514025000000 : Nat) := N3.canonical hInt2 (-6451757116924674289024804347968415594571959) (23412653353823885394097562180023500209266513) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90943294227259802124154482922945533777509561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90943294227259802124154482922945533777509561 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90943294227259802124154482922945533777509561 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25060980355371287241296828628707514025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25060980355371287241296828628707514025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25060980355371287241296828628707514025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100243921421485148965187314514830056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90943294227259802124154482922945533777509561 : Int) * 1 * (100243921421485148965187314514830056100000000 : Int) = (90943294227259802124154482922945533777509561 : Int) * 25060980355371287241296828628707514025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082P02LogArgument / pow2z (2 : Int)) = N3.frac (90943294227259802124154482922945533777509561) (100243921421485148965187314514830056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100243921421485148965187314514830056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100243921421485148965187314514830056099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90943294227259802124154482922945533777509561 : Int) * 3 ≤ (4 : Int) * 100243921421485148965187314514830056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128145803004161189488285809290483623067471317 rfl
  have hBridge42 : (q11EdgeS001G005082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100243921421485148965187314514830056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100243921421485148965187314514830056099999999 rfl
  have hInt45 : (2 : Int) * 100243921421485148965187314514830056100000000 ≤ (90943294227259802124154482922945533777509561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72342039838809108442088819739176489132528683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G005082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G005082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90943294227259802124154482922945533777509561 : Int) - (Nat.log2 25060980355371287241296828628707514025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G005082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G005082P02LogDown_exact : rdn (q11EdgeS001G005082P02LogArgument / pow2z q11EdgeS001G005082P02LogK) = q11EdgeS001G005082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G005082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P02LogArgument = N3.frac (90943294227259802124154482922945533777509561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100243921421485148965187314514830056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90943294227259802124154482922945533777509561 : Int) * 1 * (100243921421485148965187314514830056100000000 : Int) = (90943294227259802124154482922945533777509561 : Int) * 25060980355371287241296828628707514025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P02LogArgument / pow2z q11EdgeS001G005082P02LogK) = N3.frac (90943294227259802124154482922945533777509561) (100243921421485148965187314514830056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100243921421485148965187314514830056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997498981017 : Int) * 100243921421485148965187314514830056100000000 ≤ (90943294227259802124154482922945533777509561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46474842007959731217763529623782580813166336 rfl
  have hInt18 : (90943294227259802124154482922945533777509561 : Int) * 1099511627776 < ((997498981017 : Int)+1) * 100243921421485148965187314514830056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53769079413525417747423784891047475286833663 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082P02LogArgument / pow2z q11EdgeS001G005082P02LogK)) = N3.frac (997498981017) 1099511627776 := root129_rdn_cert (997498981017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P02LogDown = N3.frac (997498981017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997498981017 : Int) * 1099511627776 = (997498981017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082P02LogArgument / pow2z q11EdgeS001G005082P02LogK)) = q11EdgeS001G005082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P02LogUp_exact : rup (q11EdgeS001G005082P02LogArgument / pow2z q11EdgeS001G005082P02LogK) = q11EdgeS001G005082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G005082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P02LogArgument = N3.frac (90943294227259802124154482922945533777509561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100243921421485148965187314514830056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90943294227259802124154482922945533777509561 : Int) * 1 * (100243921421485148965187314514830056100000000 : Int) = (90943294227259802124154482922945533777509561 : Int) * 25060980355371287241296828628707514025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P02LogArgument / pow2z q11EdgeS001G005082P02LogK) = N3.frac (90943294227259802124154482922945533777509561) (100243921421485148965187314514830056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100243921421485148965187314514830056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997498981018 : Int)-1) * 100243921421485148965187314514830056100000000 < (90943294227259802124154482922945533777509561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46474842007959731217763529623782580813166335 rfl
  have hInt18 : (90943294227259802124154482922945533777509561 : Int) * 1099511627776 ≤ (997498981018 : Int) * 100243921421485148965187314514830056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53769079413525417747423784891047475286833664 rfl
  have hBridge19 : (rup (q11EdgeS001G005082P02LogArgument / pow2z q11EdgeS001G005082P02LogK)) = N3.frac (997498981018) 1099511627776 := root129_rup_cert (997498981018 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P02LogUp = N3.frac (498749490509) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997498981018 : Int) * 549755813888 = (498749490509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082P02LogArgument / pow2z q11EdgeS001G005082P02LogK)) = q11EdgeS001G005082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P02LogY_exact : logCoordinate q11EdgeS001G005082P02LogDown = q11EdgeS001G005082P02LogY := by
  have hBridge1 : q11EdgeS001G005082P02LogDown = N3.frac (997498981017) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((997498981017 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-102012646759 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082P02LogDown - (1 : Rat)) = N3.frac (-102012646759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((997498981017 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2097010608793 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082P02LogDown + (1 : Rat)) = N3.frac (2097010608793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102012646759 : Int) * 1099511627776 * (2097010608793 : Int) = (-102012646759 : Int) * 1099511627776 * (2097010608793 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082P02LogDown - (1 : Rat)) / (q11EdgeS001G005082P02LogDown + (1 : Rat))) = N3.frac (-102012646759) (2097010608793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082P02LogDown = ((q11EdgeS001G005082P02LogDown - (1 : Rat)) / (q11EdgeS001G005082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082P02LogDown = N3.frac (-102012646759) (2097010608793) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt23 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102012646759 : Int) * 2097010608793 = (-102012646759 : Int) * 2097010608793 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082P02LogDown = q11EdgeS001G005082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082P02LogH0 : Rat := ((5702331389933467736438190644413354695313021121261452595891772198979425251990659611108250579322856455300431678477144000942936492 : Rat) / 5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785)
def q11EdgeS001G005082P02LogH1 : Rat := ((432518078898574808274422569347995895650650789054851900229707901534194416928902628285671174021906054947 : Rat) / 1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465)
def q11EdgeS001G005082P02LogH2 : Rat := ((59029872482717799903206708930591453735463365403368852084160752032325905659232 : Rat) / 294650379214837192453347810273999214713292235127581444643140272510583459389785)
def q11EdgeS001G005082P02LogH3 : Rat := ((1917952656936631108849016303012927527026093528707855 : Rat) / 13400954877986212727823759136731725051014900609539093)
def q11EdgeS001G005082P02LogH4 : Rat := ((48465647648183261996922068 : Rat) / 435347895845648460402768051)
def q11EdgeS001G005082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P02LogP1 : Rat := ((10406580098776513204081 : Rat) / 4397453493390388488916849)
def q11EdgeS001G005082P02LogP2 : Rat := ((108296909352251383315450066715988140755054561 : Rat) / 19337597226531331497581182015485894734509236088801)
def q11EdgeS001G005082P02LogP3 : Rat := ((1127000461624143297176718256128619040041770652014432413758082863441 : Rat) / 85036184477586491328527506572582745949002088059908064832075114721669108049)
def q11EdgeS001G005082P02LogP4 : Rat := ((11728220575249753132155865386018726684665596341558533730853245903981874027920470086902721 : Rat) / 373942666495552244063706895265244115750320588322821281261826149955617969252111645942005339957617601)
def q11EdgeS001G005082P02LogP5 : Rat := ((122050666832455310461562287331564185033937240031542144170771286067630958074600214610733628301275206397067204401 : Rat) / 1644395485108583197136672260231150988239282199505713897171735187650291445564923964956271393378598102299992266271379027859249)
def q11EdgeS001G005082P02LogP6 : Rat := ((1270130040501032088685997801658764705912548797619503523755353946774903458481216142790164984729891110798799566585495854108905854360481 : Rat) / 7231152670506121733142995695428390709377975817948234163063037362815860036918696033231772265157692044127188920652399386723621493106286684239236586401)
theorem q11EdgeS001G005082P02LogH6_exact : hsum (q11EdgeS001G005082P02LogY ^ 2) 6 0 = q11EdgeS001G005082P02LogH6 := by
  have hBridge1 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt2 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge6 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge8 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082P02LogH5_exact : hsum (q11EdgeS001G005082P02LogY ^ 2) 5 1 = q11EdgeS001G005082P02LogH5 := by
  have hBridge1 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt2 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge6 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge8 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10406580098776513204081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4397453493390388488916849 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH6)) = q11EdgeS001G005082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P02LogY ^ 2) 5 0 q11EdgeS001G005082P02LogH6 q11EdgeS001G005082P02LogH5 q11EdgeS001G005082P02LogH6_exact hBridge32
theorem q11EdgeS001G005082P02LogH4_exact : hsum (q11EdgeS001G005082P02LogY ^ 2) 4 2 = q11EdgeS001G005082P02LogH4 := by
  have hBridge1 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt2 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge6 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge8 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P02LogH4 = N3.frac (48465647648183261996922068) (435347895845648460402768051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48371988427294273378085339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10406580098776513204081 : Int) * (1 : Int) * (48371988427294273378085339 : Int) = (10406580098776513204081 : Int) * 4397453493390388488916849 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH5) = N3.frac (10406580098776513204081) (48371988427294273378085339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48371988427294273378085339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435347895845648460402768051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48371988427294273378085339 + (10406580098776513204081 : Int) * 9) * (435347895845648460402768051 : Int) = (48465647648183261996922068 : Int) * 9 * 48371988427294273378085339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH5)) = N3.frac (48465647648183261996922068) (435347895845648460402768051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435347895845648460402768051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435347895845648460402768051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48465647648183261996922068 : Int) * 435347895845648460402768051 = (48465647648183261996922068 : Int) * 435347895845648460402768051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH5)) = q11EdgeS001G005082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P02LogY ^ 2) 4 1 q11EdgeS001G005082P02LogH5 q11EdgeS001G005082P02LogH4 q11EdgeS001G005082P02LogH5_exact hBridge32
theorem q11EdgeS001G005082P02LogH3_exact : hsum (q11EdgeS001G005082P02LogY ^ 2) 3 3 = q11EdgeS001G005082P02LogH3 := by
  have hBridge1 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt2 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge6 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge8 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P02LogH3 = N3.frac (1917952656936631108849016303012927527026093528707855) (13400954877986212727823759136731725051014900609539093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P02LogH4 = N3.frac (48465647648183261996922068) (435347895845648460402768051) := rfl
  have hInt19 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435347895845648460402768051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1914422125426601818260537019533103578716414372791299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10406580098776513204081 : Int) * (48465647648183261996922068 : Int) * (1914422125426601818260537019533103578716414372791299 : Int) = (504361644289898655497040497117706901382736559508 : Int) * 4397453493390388488916849 * 435347895845648460402768051 := rfl
  have hBridge23 : ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH4) = N3.frac (504361644289898655497040497117706901382736559508) (1914422125426601818260537019533103578716414372791299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1914422125426601818260537019533103578716414372791299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13400954877986212727823759136731725051014900609539093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1914422125426601818260537019533103578716414372791299 + (504361644289898655497040497117706901382736559508 : Int) * 7) * (13400954877986212727823759136731725051014900609539093 : Int) = (1917952656936631108849016303012927527026093528707855 : Int) * 7 * 1914422125426601818260537019533103578716414372791299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH4)) = N3.frac (1917952656936631108849016303012927527026093528707855) (13400954877986212727823759136731725051014900609539093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13400954877986212727823759136731725051014900609539093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13400954877986212727823759136731725051014900609539093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1917952656936631108849016303012927527026093528707855 : Int) * 13400954877986212727823759136731725051014900609539093 = (1917952656936631108849016303012927527026093528707855 : Int) * 13400954877986212727823759136731725051014900609539093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH4)) = q11EdgeS001G005082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P02LogY ^ 2) 3 2 q11EdgeS001G005082P02LogH4 q11EdgeS001G005082P02LogH3 q11EdgeS001G005082P02LogH4_exact hBridge32
theorem q11EdgeS001G005082P02LogH2_exact : hsum (q11EdgeS001G005082P02LogY ^ 2) 2 4 = q11EdgeS001G005082P02LogH2 := by
  have hBridge1 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt2 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge6 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge8 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P02LogH2 = N3.frac (59029872482717799903206708930591453735463365403368852084160752032325905659232) (294650379214837192453347810273999214713292235127581444643140272510583459389785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P02LogH3 = N3.frac (1917952656936631108849016303012927527026093528707855) (13400954877986212727823759136731725051014900609539093) := rfl
  have hInt19 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13400954877986212727823759136731725051014900609539093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58930075842967438490669562054799842942658447025516288928628054502116691877957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10406580098776513204081 : Int) * (1917952656936631108849016303012927527026093528707855 : Int) * (58930075842967438490669562054799842942658447025516288928628054502116691877957 : Int) = (19959327950072282507429375158322158560983675570512631106539506041842756255 : Int) * 4397453493390388488916849 * 13400954877986212727823759136731725051014900609539093 := rfl
  have hBridge23 : ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH3) = N3.frac (19959327950072282507429375158322158560983675570512631106539506041842756255) (58930075842967438490669562054799842942658447025516288928628054502116691877957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58930075842967438490669562054799842942658447025516288928628054502116691877957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (294650379214837192453347810273999214713292235127581444643140272510583459389785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58930075842967438490669562054799842942658447025516288928628054502116691877957 + (19959327950072282507429375158322158560983675570512631106539506041842756255 : Int) * 5) * (294650379214837192453347810273999214713292235127581444643140272510583459389785 : Int) = (59029872482717799903206708930591453735463365403368852084160752032325905659232 : Int) * 5 * 58930075842967438490669562054799842942658447025516288928628054502116691877957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH3)) = N3.frac (59029872482717799903206708930591453735463365403368852084160752032325905659232) (294650379214837192453347810273999214713292235127581444643140272510583459389785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (294650379214837192453347810273999214713292235127581444643140272510583459389785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (294650379214837192453347810273999214713292235127581444643140272510583459389785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59029872482717799903206708930591453735463365403368852084160752032325905659232 : Int) * 294650379214837192453347810273999214713292235127581444643140272510583459389785 = (59029872482717799903206708930591453735463365403368852084160752032325905659232 : Int) * 294650379214837192453347810273999214713292235127581444643140272510583459389785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH3)) = q11EdgeS001G005082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P02LogY ^ 2) 2 3 q11EdgeS001G005082P02LogH3 q11EdgeS001G005082P02LogH2 q11EdgeS001G005082P02LogH3_exact hBridge32
theorem q11EdgeS001G005082P02LogH1_exact : hsum (q11EdgeS001G005082P02LogY ^ 2) 1 5 = q11EdgeS001G005082P02LogH1 := by
  have hBridge1 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt2 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge6 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge8 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P02LogH1 = N3.frac (432518078898574808274422569347995895650650789054851900229707901534194416928902628285671174021906054947) (1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P02LogH2 = N3.frac (59029872482717799903206708930591453735463365403368852084160752032325905659232) (294650379214837192453347810273999214713292235127581444643140272510583459389785) := rfl
  have hInt19 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (294650379214837192453347810273999214713292235127581444643140272510583459389785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10406580098776513204081 : Int) * (59029872482717799903206708930591453735463365403368852084160752032325905659232 : Int) * (1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 : Int) = (614299096211966380841105316638941959030509541993320372298698335455662442713677222655006370857725792 : Int) * 4397453493390388488916849 * 294650379214837192453347810273999214713292235127581444643140272510583459389785 := rfl
  have hBridge23 : ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH2) = N3.frac (614299096211966380841105316638941959030509541993320372298698335455662442713677222655006370857725792) (1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 + (614299096211966380841105316638941959030509541993320372298698335455662442713677222655006370857725792 : Int) * 3) * (1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 : Int) = (432518078898574808274422569347995895650650789054851900229707901534194416928902628285671174021906054947 : Int) * 3 * 1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH2)) = N3.frac (432518078898574808274422569347995895650650789054851900229707901534194416928902628285671174021906054947) (1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (432518078898574808274422569347995895650650789054851900229707901534194416928902628285671174021906054947 : Int) * 1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 = (432518078898574808274422569347995895650650789054851900229707901534194416928902628285671174021906054947 : Int) * 1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH2)) = q11EdgeS001G005082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P02LogY ^ 2) 1 4 q11EdgeS001G005082P02LogH2 q11EdgeS001G005082P02LogH1 q11EdgeS001G005082P02LogH2_exact hBridge32
theorem q11EdgeS001G005082P02LogH0_exact : hsum (q11EdgeS001G005082P02LogY ^ 2) 0 6 = q11EdgeS001G005082P02LogH0 := by
  have hBridge1 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt2 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge6 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge8 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P02LogH0 = N3.frac (5702331389933467736438190644413354695313021121261452595891772198979425251990659611108250579322856455300431678477144000942936492) (5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P02LogH1 = N3.frac (432518078898574808274422569347995895650650789054851900229707901534194416928902628285671174021906054947) (1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465) := rfl
  have hInt19 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10406580098776513204081 : Int) * (432518078898574808274422569347995895650650789054851900229707901534194416928902628285671174021906054947 : Int) * (5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 : Int) = (4501034032226958359621262712416521063908299974153942191709773771165393108198072534770201266014030830958475846815669410638707 : Int) * 4397453493390388488916849 * 1295711339407088525680744392094070861074860838538575739572227609596216263458566853189048502953144987465 := rfl
  have hBridge23 : ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH1) = N3.frac (4501034032226958359621262712416521063908299974153942191709773771165393108198072534770201266014030830958475846815669410638707) (5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 + (4501034032226958359621262712416521063908299974153942191709773771165393108198072534770201266014030830958475846815669410638707 : Int) * 1) * (5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 : Int) = (5702331389933467736438190644413354695313021121261452595891772198979425251990659611108250579322856455300431678477144000942936492 : Int) * 1 * 5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH1)) = N3.frac (5702331389933467736438190644413354695313021121261452595891772198979425251990659611108250579322856455300431678477144000942936492) (5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5702331389933467736438190644413354695313021121261452595891772198979425251990659611108250579322856455300431678477144000942936492 : Int) * 5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 = (5702331389933467736438190644413354695313021121261452595891772198979425251990659611108250579322856455300431678477144000942936492 : Int) * 5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P02LogY ^ 2) * q11EdgeS001G005082P02LogH1)) = q11EdgeS001G005082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P02LogY ^ 2) 0 5 q11EdgeS001G005082P02LogH1 q11EdgeS001G005082P02LogH0 q11EdgeS001G005082P02LogH1_exact hBridge32
theorem q11EdgeS001G005082P02LogP0_exact : (q11EdgeS001G005082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P02LogP0 := by
  have hBridge1 : q11EdgeS001G005082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082P02LogP1_exact : (q11EdgeS001G005082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P02LogP1 := by
  have hBridge1 : q11EdgeS001G005082P02LogP1 = N3.frac (10406580098776513204081) (4397453493390388488916849) := rfl
  have hBridge2 : q11EdgeS001G005082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt4 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge8 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge10 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10406580098776513204081 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 1 * 4397453493390388488916849 := rfl
  have hBridge15 : (q11EdgeS001G005082P02LogP0 * (q11EdgeS001G005082P02LogY ^ 2)) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10406580098776513204081 : Int) * 4397453493390388488916849 = (10406580098776513204081 : Int) * 4397453493390388488916849 := rfl
  have hBridge19 : (q11EdgeS001G005082P02LogP0 * (q11EdgeS001G005082P02LogY ^ 2)) = q11EdgeS001G005082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P02LogY ^ 2) 0 q11EdgeS001G005082P02LogP0 q11EdgeS001G005082P02LogP1 q11EdgeS001G005082P02LogP0_exact hBridge19
theorem q11EdgeS001G005082P02LogP2_exact : (q11EdgeS001G005082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P02LogP2 := by
  have hBridge1 : q11EdgeS001G005082P02LogP2 = N3.frac (108296909352251383315450066715988140755054561) (19337597226531331497581182015485894734509236088801) := rfl
  have hBridge2 : q11EdgeS001G005082P02LogP1 = N3.frac (10406580098776513204081) (4397453493390388488916849) := rfl
  have hBridge3 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt4 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge8 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge10 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge9.trans hBridge8
  have hInt11 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19337597226531331497581182015485894734509236088801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10406580098776513204081 : Int) * (10406580098776513204081 : Int) * (19337597226531331497581182015485894734509236088801 : Int) = (108296909352251383315450066715988140755054561 : Int) * 4397453493390388488916849 * 4397453493390388488916849 := rfl
  have hBridge15 : (q11EdgeS001G005082P02LogP1 * (q11EdgeS001G005082P02LogY ^ 2)) = N3.frac (108296909352251383315450066715988140755054561) (19337597226531331497581182015485894734509236088801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19337597226531331497581182015485894734509236088801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19337597226531331497581182015485894734509236088801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108296909352251383315450066715988140755054561 : Int) * 19337597226531331497581182015485894734509236088801 = (108296909352251383315450066715988140755054561 : Int) * 19337597226531331497581182015485894734509236088801 := rfl
  have hBridge19 : (q11EdgeS001G005082P02LogP1 * (q11EdgeS001G005082P02LogY ^ 2)) = q11EdgeS001G005082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P02LogY ^ 2) 1 q11EdgeS001G005082P02LogP1 q11EdgeS001G005082P02LogP2 q11EdgeS001G005082P02LogP1_exact hBridge19
theorem q11EdgeS001G005082P02LogP3_exact : (q11EdgeS001G005082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P02LogP3 := by
  have hBridge1 : q11EdgeS001G005082P02LogP3 = N3.frac (1127000461624143297176718256128619040041770652014432413758082863441) (85036184477586491328527506572582745949002088059908064832075114721669108049) := rfl
  have hBridge2 : q11EdgeS001G005082P02LogP2 = N3.frac (108296909352251383315450066715988140755054561) (19337597226531331497581182015485894734509236088801) := rfl
  have hBridge3 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt4 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge8 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge10 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge9.trans hBridge8
  have hInt11 : (19337597226531331497581182015485894734509236088801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85036184477586491328527506572582745949002088059908064832075114721669108049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108296909352251383315450066715988140755054561 : Int) * (10406580098776513204081 : Int) * (85036184477586491328527506572582745949002088059908064832075114721669108049 : Int) = (1127000461624143297176718256128619040041770652014432413758082863441 : Int) * 19337597226531331497581182015485894734509236088801 * 4397453493390388488916849 := rfl
  have hBridge15 : (q11EdgeS001G005082P02LogP2 * (q11EdgeS001G005082P02LogY ^ 2)) = N3.frac (1127000461624143297176718256128619040041770652014432413758082863441) (85036184477586491328527506572582745949002088059908064832075114721669108049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85036184477586491328527506572582745949002088059908064832075114721669108049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85036184477586491328527506572582745949002088059908064832075114721669108049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1127000461624143297176718256128619040041770652014432413758082863441 : Int) * 85036184477586491328527506572582745949002088059908064832075114721669108049 = (1127000461624143297176718256128619040041770652014432413758082863441 : Int) * 85036184477586491328527506572582745949002088059908064832075114721669108049 := rfl
  have hBridge19 : (q11EdgeS001G005082P02LogP2 * (q11EdgeS001G005082P02LogY ^ 2)) = q11EdgeS001G005082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P02LogY ^ 2) 2 q11EdgeS001G005082P02LogP2 q11EdgeS001G005082P02LogP3 q11EdgeS001G005082P02LogP2_exact hBridge19
theorem q11EdgeS001G005082P02LogP4_exact : (q11EdgeS001G005082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P02LogP4 := by
  have hBridge1 : q11EdgeS001G005082P02LogP4 = N3.frac (11728220575249753132155865386018726684665596341558533730853245903981874027920470086902721) (373942666495552244063706895265244115750320588322821281261826149955617969252111645942005339957617601) := rfl
  have hBridge2 : q11EdgeS001G005082P02LogP3 = N3.frac (1127000461624143297176718256128619040041770652014432413758082863441) (85036184477586491328527506572582745949002088059908064832075114721669108049) := rfl
  have hBridge3 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt4 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge8 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge10 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge9.trans hBridge8
  have hInt11 : (85036184477586491328527506572582745949002088059908064832075114721669108049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (373942666495552244063706895265244115750320588322821281261826149955617969252111645942005339957617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1127000461624143297176718256128619040041770652014432413758082863441 : Int) * (10406580098776513204081 : Int) * (373942666495552244063706895265244115750320588322821281261826149955617969252111645942005339957617601 : Int) = (11728220575249753132155865386018726684665596341558533730853245903981874027920470086902721 : Int) * 85036184477586491328527506572582745949002088059908064832075114721669108049 * 4397453493390388488916849 := rfl
  have hBridge15 : (q11EdgeS001G005082P02LogP3 * (q11EdgeS001G005082P02LogY ^ 2)) = N3.frac (11728220575249753132155865386018726684665596341558533730853245903981874027920470086902721) (373942666495552244063706895265244115750320588322821281261826149955617969252111645942005339957617601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (373942666495552244063706895265244115750320588322821281261826149955617969252111645942005339957617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (373942666495552244063706895265244115750320588322821281261826149955617969252111645942005339957617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11728220575249753132155865386018726684665596341558533730853245903981874027920470086902721 : Int) * 373942666495552244063706895265244115750320588322821281261826149955617969252111645942005339957617601 = (11728220575249753132155865386018726684665596341558533730853245903981874027920470086902721 : Int) * 373942666495552244063706895265244115750320588322821281261826149955617969252111645942005339957617601 := rfl
  have hBridge19 : (q11EdgeS001G005082P02LogP3 * (q11EdgeS001G005082P02LogY ^ 2)) = q11EdgeS001G005082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P02LogY ^ 2) 3 q11EdgeS001G005082P02LogP3 q11EdgeS001G005082P02LogP4 q11EdgeS001G005082P02LogP3_exact hBridge19
theorem q11EdgeS001G005082P02LogP5_exact : (q11EdgeS001G005082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P02LogP5 := by
  have hBridge1 : q11EdgeS001G005082P02LogP5 = N3.frac (122050666832455310461562287331564185033937240031542144170771286067630958074600214610733628301275206397067204401) (1644395485108583197136672260231150988239282199505713897171735187650291445564923964956271393378598102299992266271379027859249) := rfl
  have hBridge2 : q11EdgeS001G005082P02LogP4 = N3.frac (11728220575249753132155865386018726684665596341558533730853245903981874027920470086902721) (373942666495552244063706895265244115750320588322821281261826149955617969252111645942005339957617601) := rfl
  have hBridge3 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt4 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge8 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge10 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge9.trans hBridge8
  have hInt11 : (373942666495552244063706895265244115750320588322821281261826149955617969252111645942005339957617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1644395485108583197136672260231150988239282199505713897171735187650291445564923964956271393378598102299992266271379027859249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11728220575249753132155865386018726684665596341558533730853245903981874027920470086902721 : Int) * (10406580098776513204081 : Int) * (1644395485108583197136672260231150988239282199505713897171735187650291445564923964956271393378598102299992266271379027859249 : Int) = (122050666832455310461562287331564185033937240031542144170771286067630958074600214610733628301275206397067204401 : Int) * 373942666495552244063706895265244115750320588322821281261826149955617969252111645942005339957617601 * 4397453493390388488916849 := rfl
  have hBridge15 : (q11EdgeS001G005082P02LogP4 * (q11EdgeS001G005082P02LogY ^ 2)) = N3.frac (122050666832455310461562287331564185033937240031542144170771286067630958074600214610733628301275206397067204401) (1644395485108583197136672260231150988239282199505713897171735187650291445564923964956271393378598102299992266271379027859249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1644395485108583197136672260231150988239282199505713897171735187650291445564923964956271393378598102299992266271379027859249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1644395485108583197136672260231150988239282199505713897171735187650291445564923964956271393378598102299992266271379027859249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122050666832455310461562287331564185033937240031542144170771286067630958074600214610733628301275206397067204401 : Int) * 1644395485108583197136672260231150988239282199505713897171735187650291445564923964956271393378598102299992266271379027859249 = (122050666832455310461562287331564185033937240031542144170771286067630958074600214610733628301275206397067204401 : Int) * 1644395485108583197136672260231150988239282199505713897171735187650291445564923964956271393378598102299992266271379027859249 := rfl
  have hBridge19 : (q11EdgeS001G005082P02LogP4 * (q11EdgeS001G005082P02LogY ^ 2)) = q11EdgeS001G005082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P02LogY ^ 2) 4 q11EdgeS001G005082P02LogP4 q11EdgeS001G005082P02LogP5 q11EdgeS001G005082P02LogP4_exact hBridge19
theorem q11EdgeS001G005082P02LogP6_exact : (q11EdgeS001G005082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P02LogP6 := by
  have hBridge1 : q11EdgeS001G005082P02LogP6 = N3.frac (1270130040501032088685997801658764705912548797619503523755353946774903458481216142790164984729891110798799566585495854108905854360481) (7231152670506121733142995695428390709377975817948234163063037362815860036918696033231772265157692044127188920652399386723621493106286684239236586401) := rfl
  have hBridge2 : q11EdgeS001G005082P02LogP5 = N3.frac (122050666832455310461562287331564185033937240031542144170771286067630958074600214610733628301275206397067204401) (1644395485108583197136672260231150988239282199505713897171735187650291445564923964956271393378598102299992266271379027859249) := rfl
  have hBridge3 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hInt4 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge8 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge10 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge9.trans hBridge8
  have hInt11 : (1644395485108583197136672260231150988239282199505713897171735187650291445564923964956271393378598102299992266271379027859249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7231152670506121733142995695428390709377975817948234163063037362815860036918696033231772265157692044127188920652399386723621493106286684239236586401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122050666832455310461562287331564185033937240031542144170771286067630958074600214610733628301275206397067204401 : Int) * (10406580098776513204081 : Int) * (7231152670506121733142995695428390709377975817948234163063037362815860036918696033231772265157692044127188920652399386723621493106286684239236586401 : Int) = (1270130040501032088685997801658764705912548797619503523755353946774903458481216142790164984729891110798799566585495854108905854360481 : Int) * 1644395485108583197136672260231150988239282199505713897171735187650291445564923964956271393378598102299992266271379027859249 * 4397453493390388488916849 := rfl
  have hBridge15 : (q11EdgeS001G005082P02LogP5 * (q11EdgeS001G005082P02LogY ^ 2)) = N3.frac (1270130040501032088685997801658764705912548797619503523755353946774903458481216142790164984729891110798799566585495854108905854360481) (7231152670506121733142995695428390709377975817948234163063037362815860036918696033231772265157692044127188920652399386723621493106286684239236586401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7231152670506121733142995695428390709377975817948234163063037362815860036918696033231772265157692044127188920652399386723621493106286684239236586401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7231152670506121733142995695428390709377975817948234163063037362815860036918696033231772265157692044127188920652399386723621493106286684239236586401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1270130040501032088685997801658764705912548797619503523755353946774903458481216142790164984729891110798799566585495854108905854360481 : Int) * 7231152670506121733142995695428390709377975817948234163063037362815860036918696033231772265157692044127188920652399386723621493106286684239236586401 = (1270130040501032088685997801658764705912548797619503523755353946774903458481216142790164984729891110798799566585495854108905854360481 : Int) * 7231152670506121733142995695428390709377975817948234163063037362815860036918696033231772265157692044127188920652399386723621493106286684239236586401 := rfl
  have hBridge19 : (q11EdgeS001G005082P02LogP5 * (q11EdgeS001G005082P02LogY ^ 2)) = q11EdgeS001G005082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P02LogY ^ 2) 5 q11EdgeS001G005082P02LogP5 q11EdgeS001G005082P02LogP6 q11EdgeS001G005082P02LogP5_exact hBridge19
def q11EdgeS001G005082P02LogPositive : QI := ⟨((1417187038453 : Rat) / 1099511627776), ((177148379807 : Rat) / 137438953472)⟩
theorem q11EdgeS001G005082P02LogPositive_exact : logPos q11EdgeS001G005082P02LogArgument q11EdgeS001G005082P02LogK = q11EdgeS001G005082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082P02LogArgument q11EdgeS001G005082P02LogK q11EdgeS001G005082P02LogDown q11EdgeS001G005082P02LogUp q11EdgeS001G005082P02LogY q11EdgeS001G005082P02LogH0 q11EdgeS001G005082P02LogP6 q11EdgeS001G005082P02LogPositive
    q11EdgeS001G005082P02LogDown_exact q11EdgeS001G005082P02LogUp_exact q11EdgeS001G005082P02LogY_exact q11EdgeS001G005082P02LogH0_exact q11EdgeS001G005082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P02LogDown = N3.frac (997498981017) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082P02LogUp = N3.frac (498749490509) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G005082P02LogY = N3.frac (-102012646759) (2097010608793) := rfl
  have hBridge7 : q11EdgeS001G005082P02LogH0 = N3.frac (5702331389933467736438190644413354695313021121261452595891772198979425251990659611108250579322856455300431678477144000942936492) (5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785) := rfl
  have hBridge8 : q11EdgeS001G005082P02LogP6 = N3.frac (1270130040501032088685997801658764705912548797619503523755353946774903458481216142790164984729891110798799566585495854108905854360481) (7231152670506121733142995695428390709377975817948234163063037362815860036918696033231772265157692044127188920652399386723621493106286684239236586401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (997498981017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997498981016 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2097010608793 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097010608792 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102012646759 : Int) * 1 < (0 : Int) * 2097010608793 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102012646758 rfl
  have hBridge16 : q11EdgeS001G005082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G005082P02LogY) = N3.frac (102012646759) (2097010608793) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102012646759) (2097010608793))
  have hInt18 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102012646759 : Int) * (5702331389933467736438190644413354695313021121261452595891772198979425251990659611108250579322856455300431678477144000942936492 : Int) * (11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505 : Int) = (-581709917784040332709192455045638129315141296576350668147930931928984768540167720475394278858919664989425810036702354023367743274566629428 : Int) * 2097010608793 * 5697830355901240778078569381700938174249112821287298653700062425208259858882461538573480378056842424469473202630328331532297785 := rfl
  have hBridge22 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogH0) = N3.frac (-581709917784040332709192455045638129315141296576350668147930931928984768540167720475394278858919664989425810036702354023367743274566629428) (11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-581709917784040332709192455045638129315141296576350668147930931928984768540167720475394278858919664989425810036702354023367743274566629428 : Int) * (11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505 : Int) = (-1163419835568080665418384910091276258630282593152701336295861863857969537080335440950788557717839329978851620073404708046735486549133258856 : Int) * 1 * 11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogH0)) = N3.frac (-1163419835568080665418384910091276258630282593152701336295861863857969537080335440950788557717839329978851620073404708046735486549133258856) (11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7231152670506121733142995695428390709377975817948234163063037362815860036918696033231772265157692044127188920652399386723621493106286684239236586401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15163803863853170071051561688594068008408974204341658658444140813834191876774754224491072917028664415601969058821012608689481348892513892372110872106320154823993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102012646759 : Int) * (1270130040501032088685997801658764705912548797619503523755353946774903458481216142790164984729891110798799566585495854108905854360481 : Int) * (15163803863853170071051561688594068008408974204341658658444140813834191876774754224491072917028664415601969058821012608689481348892513892372110872106320154823993 : Int) = (129569327159626149838048654210066108200553359236908593057810687307364713796371725011181605246581010914452070507328488338070811636862848102331079 : Int) * 2097010608793 * 7231152670506121733142995695428390709377975817948234163063037362815860036918696033231772265157692044127188920652399386723621493106286684239236586401 := rfl
  have hBridge32 : ((-q11EdgeS001G005082P02LogY) * q11EdgeS001G005082P02LogP6) = N3.frac (129569327159626149838048654210066108200553359236908593057810687307364713796371725011181605246581010914452070507328488338070811636862848102331079) (15163803863853170071051561688594068008408974204341658658444140813834191876774754224491072917028664415601969058821012608689481348892513892372110872106320154823993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2097010608793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102012646759 : Int) * (-102012646759 : Int) * (4397453493390388488916849 : Int) = (10406580098776513204081 : Int) * 2097010608793 * 2097010608793 := rfl
  have hBridge37 : (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) = N3.frac (10406580098776513204081) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G005082P02LogY ^ 2) = (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogY) := pow_two q11EdgeS001G005082P02LogY
  have hBridge39 : (q11EdgeS001G005082P02LogY ^ 2) = N3.frac (10406580098776513204081) (4397453493390388488916849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4397453493390388488916849 - (10406580098776513204081 : Int) * 1) * (4397453493390388488916849 : Int) = (4387046913291611975712768 : Int) * 1 * 4397453493390388488916849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G005082P02LogY ^ 2)) = N3.frac (4387046913291611975712768) (4397453493390388488916849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15163803863853170071051561688594068008408974204341658658444140813834191876774754224491072917028664415601969058821012608689481348892513892372110872106320154823993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4397453493390388488916849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15127918699917153058521788513831490684722084672928990386943332711056809429999707997802361273792681609306694329730036648126984801497256078845176704336693848702976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4387046913291611975712768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (129569327159626149838048654210066108200553359236908593057810687307364713796371725011181605246581010914452070507328488338070811636862848102331079 : Int) * 4397453493390388488916849 * (15127918699917153058521788513831490684722084672928990386943332711056809429999707997802361273792681609306694329730036648126984801497256078845176704336693848702976 : Int) = (129569327159626149838048654210066108200553359236908593057810687307364713796371725011181605246581010914452070507328488338070811636862848102331079 : Int) * 15163803863853170071051561688594068008408974204341658658444140813834191876774754224491072917028664415601969058821012608689481348892513892372110872106320154823993 * (4387046913291611975712768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G005082P02LogY) * q11EdgeS001G005082P02LogP6) / ((1 : Rat) - (q11EdgeS001G005082P02LogY ^ 2))) = N3.frac (129569327159626149838048654210066108200553359236908593057810687307364713796371725011181605246581010914452070507328488338070811636862848102331079) (15127918699917153058521788513831490684722084672928990386943332711056809429999707997802361273792681609306694329730036648126984801497256078845176704336693848702976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15127918699917153058521788513831490684722084672928990386943332711056809429999707997802361273792681609306694329730036648126984801497256078845176704336693848702976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7563959349958576529260894256915745342361042336464495193471666355528404714999853998901180636896340804653347164865018324063492400748628039422588352168346924351488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (129569327159626149838048654210066108200553359236908593057810687307364713796371725011181605246581010914452070507328488338070811636862848102331079 : Int) * (7563959349958576529260894256915745342361042336464495193471666355528404714999853998901180636896340804653347164865018324063492400748628039422588352168346924351488 : Int) = (129569327159626149838048654210066108200553359236908593057810687307364713796371725011181605246581010914452070507328488338070811636862848102331079 : Int) * 1 * 15127918699917153058521788513831490684722084672928990386943332711056809429999707997802361273792681609306694329730036648126984801497256078845176704336693848702976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G005082P02LogY) * q11EdgeS001G005082P02LogP6) / ((1 : Rat) - (q11EdgeS001G005082P02LogY ^ 2)))) = N3.frac (129569327159626149838048654210066108200553359236908593057810687307364713796371725011181605246581010914452070507328488338070811636862848102331079) (7563959349958576529260894256915745342361042336464495193471666355528404714999853998901180636896340804653347164865018324063492400748628039422588352168346924351488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G005082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G005082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G005082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G005082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((498749490509 : Int) * 1099511627776 - (997498981017 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G005082P02LogUp - q11EdgeS001G005082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997498981017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (997498981017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (997498981017 : Int) = (1 : Int) * 1099511627776 * (997498981017 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G005082P02LogUp - q11EdgeS001G005082P02LogDown) / q11EdgeS001G005082P02LogDown) = N3.frac (1) (997498981017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7563959349958576529260894256915745342361042336464495193471666355528404714999853998901180636896340804653347164865018324063492400748628039422588352168346924351488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (37819796749792882646304471284578726711805211682322475967358331777642023574999269994505903184481704023266735824325091620317462003743140197112941760841734621757440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1163419835568080665418384910091276258630282593152701336295861863857969537080335440950788557717839329978851620073404708046735486549133258856 : Int) * 7563959349958576529260894256915745342361042336464495193471666355528404714999853998901180636896340804653347164865018324063492400748628039422588352168346924351488 - (129569327159626149838048654210066108200553359236908593057810687307364713796371725011181605246581010914452070507328488338070811636862848102331079 : Int) * 11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505) * (37819796749792882646304471284578726711805211682322475967358331777642023574999269994505903184481704023266735824325091620317462003743140197112941760841734621757440 : Int) = (-3682523375534764746975166138983473002166082546906240593759945983338904406378153069582443664149823626119297252806438043074218683408109468543148339406475010391523 : Int) * 11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505 * 7563959349958576529260894256915745342361042336464495193471666355528404714999853998901180636896340804653347164865018324063492400748628039422588352168346924351488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P02LogY) * q11EdgeS001G005082P02LogP6) / ((1 : Rat) - (q11EdgeS001G005082P02LogY ^ 2))))) = N3.frac (-3682523375534764746975166138983473002166082546906240593759945983338904406378153069582443664149823626119297252806438043074218683408109468543148339406475010391523) (37819796749792882646304471284578726711805211682322475967358331777642023574999269994505903184481704023266735824325091620317462003743140197112941760841734621757440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G005082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (37819796749792882646304471284578726711805211682322475967358331777642023574999269994505903184481704023266735824325091620317462003743140197112941760841734621757440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3606776881198204292898604515512345000439187210304496380554040124668314321041037558985319441269083406759904463226803934127565575002969760619444061359570944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3682523375534764746975166138983473002166082546906240593759945983338904406378153069582443664149823626119297252806438043074218683408109468543148339406475010391523 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 37819796749792882646304471284578726711805211682322475967358331777642023574999269994505903184481704023266735824325091620317462003743140197112941760841734621757440) * (3606776881198204292898604515512345000439187210304496380554040124668314321041037558985319441269083406759904463226803934127565575002969760619444061359570944000000000000000000000 : Int) = (4648861655941340944293999715205061407514465427892572786827748993725492661792734622444941558117739284692763727210273703880859781929624077445220757139599193297081105645403137421 : Int) * 37819796749792882646304471284578726711805211682322475967358331777642023574999269994505903184481704023266735824325091620317462003743140197112941760841734621757440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P02LogY) * q11EdgeS001G005082P02LogP6) / ((1 : Rat) - (q11EdgeS001G005082P02LogY ^ 2))))) + ((q11EdgeS001G005082P02LogK : Rat) * L2.lo)) = N3.frac (4648861655941340944293999715205061407514465427892572786827748993725492661792734622444941558117739284692763727210273703880859781929624077445220757139599193297081105645403137421) (3606776881198204292898604515512345000439187210304496380554040124668314321041037558985319441269083406759904463226803934127565575002969760619444061359570944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7563959349958576529260894256915745342361042336464495193471666355528404714999853998901180636896340804653347164865018324063492400748628039422588352168346924351488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1800942702371089649824022442122796510085962461062975046064682465602001122619012856881233484975319239203177896396432934300831523987768580814901988611511172464640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1163419835568080665418384910091276258630282593152701336295861863857969537080335440950788557717839329978851620073404708046735486549133258856 : Int) * 7563959349958576529260894256915745342361042336464495193471666355528404714999853998901180636896340804653347164865018324063492400748628039422588352168346924351488 + (129569327159626149838048654210066108200553359236908593057810687307364713796371725011181605246581010914452070507328488338070811636862848102331079 : Int) * 11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505) * (1800942702371089649824022442122796510085962461062975046064682465602001122619012856881233484975319239203177896396432934300831523987768580814901988611511172464640 : Int) = (-175358255977845878632471168701046410556168592678340885153635886392998753727203809330252652401551119728725942237920423740643505243963147039763427179904475575273 : Int) * 11948410703427696784222617787907173954641385993007819959753977188308077036487254939634381540353818930896000120691824263432019716665015423505 * 7563959349958576529260894256915745342361042336464495193471666355528404714999853998901180636896340804653347164865018324063492400748628039422588352168346924351488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P02LogY) * q11EdgeS001G005082P02LogP6) / ((1 : Rat) - (q11EdgeS001G005082P02LogY ^ 2))))) = N3.frac (-175358255977845878632471168701046410556168592678340885153635886392998753727203809330252652401551119728725942237920423740643505243963147039763427179904475575273) (1800942702371089649824022442122796510085962461062975046064682465602001122619012856881233484975319239203177896396432934300831523987768580814901988611511172464640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1800942702371089649824022442122796510085962461062975046064682465602001122619012856881233484975319239203177896396432934300831523987768580814901988611511172464640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997498981017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37819796749792882646304471284578726711805211682322475967358331777642023574999269994505903184481704023266735824325091620317462003743140197112941760841734621757440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-175358255977845878632471168701046410556168592678340885153635886392998753727203809330252652401551119728725942237920423740643505243963147039763427179904475575273 : Int) * 997498981017 + (1 : Int) * 1800942702371089649824022442122796510085962461062975046064682465602001122619012856881233484975319239203177896396432934300831523987768580814901988611511172464640) * (37819796749792882646304471284578726711805211682322475967358331777642023574999269994505903184481704023266735824325091620317462003743140197112941760841734621757440 : Int) = (-3682523375496848829342898963864995772852014590074146347234986358038698970358418277442501926049441348456983679684099677338883422085300915451223377928325506384413 : Int) * 1800942702371089649824022442122796510085962461062975046064682465602001122619012856881233484975319239203177896396432934300831523987768580814901988611511172464640 * 997498981017 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P02LogY) * q11EdgeS001G005082P02LogP6) / ((1 : Rat) - (q11EdgeS001G005082P02LogY ^ 2))))) + ((q11EdgeS001G005082P02LogUp - q11EdgeS001G005082P02LogDown) / q11EdgeS001G005082P02LogDown)) = N3.frac (-3682523375496848829342898963864995772852014590074146347234986358038698970358418277442501926049441348456983679684099677338883422085300915451223377928325506384413) (37819796749792882646304471284578726711805211682322475967358331777642023574999269994505903184481704023266735824325091620317462003743140197112941760841734621757440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G005082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37819796749792882646304471284578726711805211682322475967358331777642023574999269994505903184481704023266735824325091620317462003743140197112941760841734621757440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3606776881198204292898604515512345000439187210304496380554040124668314321041037558985319441269083406759904463226803934127565575002969760619444061359570944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3682523375496848829342898963864995772852014590074146347234986358038698970358418277442501926049441348456983679684099677338883422085300915451223377928325506384413 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 37819796749792882646304471284578726711805211682322475967358331777642023574999269994505903184481704023266735824325091620317462003743140197112941760841734621757440) * (3606776881198204292898604515512345000439187210304496380554040124668314321041037558985319441269083406759904463226803934127565575002969760619444061359570944000000000000000000000 : Int) = (4648861655944956887984100076897305269152217665155417988315153821669757110717223782572126024026779813719875293705339562128794956201346750511604108035064642096341806207087123059 : Int) * 37819796749792882646304471284578726711805211682322475967358331777642023574999269994505903184481704023266735824325091620317462003743140197112941760841734621757440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P02LogY) * q11EdgeS001G005082P02LogP6) / ((1 : Rat) - (q11EdgeS001G005082P02LogY ^ 2))))) + ((q11EdgeS001G005082P02LogUp - q11EdgeS001G005082P02LogDown) / q11EdgeS001G005082P02LogDown)) + ((q11EdgeS001G005082P02LogK : Rat) * L2.hi)) = N3.frac (4648861655944956887984100076897305269152217665155417988315153821669757110717223782572126024026779813719875293705339562128794956201346750511604108035064642096341806207087123059) (3606776881198204292898604515512345000439187210304496380554040124668314321041037558985319441269083406759904463226803934127565575002969760619444061359570944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3606776881198204292898604515512345000439187210304496380554040124668314321041037558985319441269083406759904463226803934127565575002969760619444061359570944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417187038453 : Int) * 3606776881198204292898604515512345000439187210304496380554040124668314321041037558985319441269083406759904463226803934127565575002969760619444061359570944000000000000000000000 ≤ (4648861655941340944293999715205061407514465427892572786827748993725492661792734622444941558117739284692763727210273703880859781929624077445220757139599193297081105645403137421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3463683278248253619364376676654853990774948198501163814243165511397204958085318826928246477809559087525952129798793650840597935372686068755123816180605185671026677501128605696 rfl
  have hInt115 : (4648861655941340944293999715205061407514465427892572786827748993725492661792734622444941558117739284692763727210273703880859781929624077445220757139599193297081105645403137421 : Int) * 1099511627776 < ((1417187038453 : Int)+1) * 3606776881198204292898604515512345000439187210304496380554040124668314321041037558985319441269083406759904463226803934127565575002969760619444061359570944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143093602949950673534227838857491009664239011803332566310874613271109362955718732057072963459524319233952333428010283286967639630283691864320245178965758328973322498871394303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P02LogY) * q11EdgeS001G005082P02LogP6) / ((1 : Rat) - (q11EdgeS001G005082P02LogY ^ 2))))) + ((q11EdgeS001G005082P02LogK : Rat) * L2.lo))) = N3.frac (1417187038453) 1099511627776 := root129_rdn_cert (1417187038453 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3606776881198204292898604515512345000439187210304496380554040124668314321041037558985319441269083406759904463226803934127565575002969760619444061359570944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417187038456 : Int)-1) * 3606776881198204292898604515512345000439187210304496380554040124668314321041037558985319441269083406759904463226803934127565575002969760619444061359570944000000000000000000000 < (4648861655944956887984100076897305269152217665155417988315153821669757110717223782572126024026779813719875293705339562128794956201346750511604108035064642096341806207087123059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225901648500449814612569908899247636553264030419349788014501302033265276710951008427939220227008386553268077854864637013498376231777995814838519902980837634303222049914486783 rfl
  have hInt119 : (4648861655944956887984100076897305269152217665155417988315153821669757110717223782572126024026779813719875293705339562128794956201346750511604108035064642096341806207087123059 : Int) * 1099511627776 ≤ (1417187038456 : Int) * 3606776881198204292898604515512345000439187210304496380554040124668314321041037558985319441269083406759904463226803934127565575002969760619444061359570944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3380875232697754478286034606613097363885923179885146592539538822635049044330086550557380221042075020206636385371939297114067198771191764804605541456590106365696777950085513216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P02LogY) * q11EdgeS001G005082P02LogP6) / ((1 : Rat) - (q11EdgeS001G005082P02LogY ^ 2))))) + ((q11EdgeS001G005082P02LogUp - q11EdgeS001G005082P02LogDown) / q11EdgeS001G005082P02LogDown)) + ((q11EdgeS001G005082P02LogK : Rat) * L2.hi))) = N3.frac (1417187038456) 1099511627776 := root129_rup_cert (1417187038456 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G005082P02LogPositive.lo = N3.frac (1417187038453) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G005082P02LogPositive.hi = N3.frac (177148379807) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417187038453 : Int) * 1099511627776 = (1417187038453 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P02LogY) * q11EdgeS001G005082P02LogP6) / ((1 : Rat) - (q11EdgeS001G005082P02LogY ^ 2))))) + ((q11EdgeS001G005082P02LogK : Rat) * L2.lo))) = q11EdgeS001G005082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417187038456 : Int) * 137438953472 = (177148379807 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G005082P02LogY * q11EdgeS001G005082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P02LogY) * q11EdgeS001G005082P02LogP6) / ((1 : Rat) - (q11EdgeS001G005082P02LogY ^ 2))))) + ((q11EdgeS001G005082P02LogUp - q11EdgeS001G005082P02LogDown) / q11EdgeS001G005082P02LogDown)) + ((q11EdgeS001G005082P02LogK : Rat) * L2.hi))) = q11EdgeS001G005082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G005082P02LogValue : QI := ⟨((1417187038453 : Rat) / 1099511627776), ((177148379807 : Rat) / 137438953472)⟩
theorem q11EdgeS001G005082P02LogValue_exact : logI q11EdgeS001G005082P02LogArgument = q11EdgeS001G005082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082P02LogArgument q11EdgeS001G005082P02LogK q11EdgeS001G005082P02LogPositive q11EdgeS001G005082P02LogValue q11EdgeS001G005082P02LogK_exact q11EdgeS001G005082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P02LogArgument = N3.frac (90943294227259802124154482922945533777509561) (25060980355371287241296828628707514025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt7 : (0 : Int) * 25060980355371287241296828628707514025000000 < (90943294227259802124154482922945533777509561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90943294227259802124154482922945533777509560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P02LogPositive.lo = N3.frac (1417187038453) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G005082P02LogPositive.hi = N3.frac (177148379807) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G005082P02LogValue.lo = N3.frac (1417187038453) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G005082P02LogValue.hi = N3.frac (177148379807) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1417187038453 : Int) * 1099511627776 = (1417187038453 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G005082P02LogPositive.lo = q11EdgeS001G005082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (177148379807 : Int) * 137438953472 = (177148379807 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G005082P02LogPositive.hi = q11EdgeS001G005082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082P02AtanMagnitude : Rat := ((9528037472185589106581 : Rat) / 399745113650000000000)
def q11EdgeS001G005082P02AtanReduced : Rat := ((399745113650000000000 : Rat) / 9528037472185589106581)
def q11EdgeS001G005082P02AtanRatio : Rat := ((399745113650000000000 : Rat) / 9528037472185589106581)
def q11EdgeS001G005082P02AtanDown : Rat := ((23064791773 : Rat) / 549755813888)
def q11EdgeS001G005082P02AtanUp : Rat := ((46129583547 : Rat) / 1099511627776)
def q11EdgeS001G005082P02AtanIndex : Nat := 0
theorem q11EdgeS001G005082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082P02AtanArgument = q11EdgeS001G005082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082P02AtanArgument = N3.frac (9528037472185589106581) (399745113650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (0 : Int) * 399745113650000000000 ≤ (9528037472185589106581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9528037472185589106581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082P02AtanMagnitude = N3.frac (9528037472185589106581) (399745113650000000000) := rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9528037472185589106581 : Int) * 399745113650000000000 = (9528037472185589106581 : Int) * 399745113650000000000 := rfl
  have hBridge11 : q11EdgeS001G005082P02AtanArgument = q11EdgeS001G005082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082P02AtanMagnitude = q11EdgeS001G005082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G005082P02AtanMagnitude = N3.frac (9528037472185589106581) (399745113650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (1 : Int) * 399745113650000000000 < (9528037472185589106581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9128292358535589106580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9528037472185589106581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9528037472185589106581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399745113650000000000 * (9528037472185589106581 : Int) = (399745113650000000000 : Int) * 1 * (9528037472185589106581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082P02AtanMagnitude) = N3.frac (399745113650000000000) (9528037472185589106581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082P02AtanReduced = N3.frac (399745113650000000000) (9528037472185589106581) := rfl
  have hInt14 : (9528037472185589106581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9528037472185589106581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399745113650000000000 : Int) * 9528037472185589106581 = (399745113650000000000 : Int) * 9528037472185589106581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082P02AtanMagnitude) = q11EdgeS001G005082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082P02AtanIndex_exact : atIdx q11EdgeS001G005082P02AtanReduced = q11EdgeS001G005082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G005082P02AtanReduced = N3.frac (399745113650000000000) (9528037472185589106581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9528037472185589106581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9528037472185589106580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399745113650000000000 : Int) * 8 < (1 : Int) * 9528037472185589106581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6330076562985589106580 rfl
  have hBridge13 : q11EdgeS001G005082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082P02AtanIndex]
theorem q11EdgeS001G005082P02AtanRatio_exact : (q11EdgeS001G005082P02AtanReduced - (q11EdgeS001G005082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082P02AtanReduced * ((q11EdgeS001G005082P02AtanIndex : Rat) / 4)) = q11EdgeS001G005082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G005082P02AtanReduced = N3.frac (399745113650000000000) (9528037472185589106581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9528037472185589106581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9528037472185589106581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399745113650000000000 : Int) * 1 - (0 : Int) * 9528037472185589106581) * (9528037472185589106581 : Int) = (399745113650000000000 : Int) * 9528037472185589106581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082P02AtanReduced - ((q11EdgeS001G005082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (399745113650000000000) (9528037472185589106581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9528037472185589106581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399745113650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9528037472185589106581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082P02AtanReduced * ((q11EdgeS001G005082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082P02AtanReduced * ((q11EdgeS001G005082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9528037472185589106581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9528037472185589106581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399745113650000000000 : Int) * 1 * (9528037472185589106581 : Int) = (399745113650000000000 : Int) * 9528037472185589106581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P02AtanReduced - ((q11EdgeS001G005082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P02AtanReduced * ((q11EdgeS001G005082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399745113650000000000) (9528037472185589106581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082P02AtanRatio = N3.frac (399745113650000000000) (9528037472185589106581) := rfl
  have hInt35 : (9528037472185589106581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9528037472185589106581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399745113650000000000 : Int) * 9528037472185589106581 = (399745113650000000000 : Int) * 9528037472185589106581 := rfl
  have hBridge38 : ((q11EdgeS001G005082P02AtanReduced - ((q11EdgeS001G005082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P02AtanReduced * ((q11EdgeS001G005082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082P02AtanDown_exact : rdn q11EdgeS001G005082P02AtanRatio = q11EdgeS001G005082P02AtanDown := by
  have hBridge1 : q11EdgeS001G005082P02AtanRatio = N3.frac (399745113650000000000) (9528037472185589106581) := rfl
  have hInt2 : 0 < (9528037472185589106581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46129583546 : Int) * 9528037472185589106581 ≤ (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2209832833144262083774 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 < ((46129583546 : Int)+1) * 9528037472185589106581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7318204639041327022806 rfl
  have hBridge5 : (rdn q11EdgeS001G005082P02AtanRatio) = N3.frac (46129583546) 1099511627776 := root129_rdn_cert (46129583546 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46129583546 : Int) * 549755813888 = (23064791773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082P02AtanRatio) = q11EdgeS001G005082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082P02AtanUp_exact : rup q11EdgeS001G005082P02AtanRatio = q11EdgeS001G005082P02AtanUp := by
  have hBridge1 : q11EdgeS001G005082P02AtanRatio = N3.frac (399745113650000000000) (9528037472185589106581) := rfl
  have hInt2 : 0 < (9528037472185589106581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46129583547 : Int)-1) * 9528037472185589106581 < (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2209832833144262083773 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 ≤ (46129583547 : Int) * 9528037472185589106581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7318204639041327022807 rfl
  have hBridge5 : (rup q11EdgeS001G005082P02AtanRatio) = N3.frac (46129583547) 1099511627776 := root129_rup_cert (46129583547 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P02AtanUp = N3.frac (46129583547) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46129583547 : Int) * 1099511627776 = (46129583547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082P02AtanRatio) = q11EdgeS001G005082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082P02AtanH0 : Rat := ((8732667580427764439784498000387455333314808549964452402812700634658445365079747526504165476708452788009841897465529866957 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G005082P02AtanH1 : Rat := ((9626807799785781402376814451626212105480474460331639287236824502533881362302589546445475516500507 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G005082P02AtanH2 : Rat := ((19107619961752643695030014064633084702551684870820824497164040634573106237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G005082P02AtanH3 : Rat := ((9030678959078837274057559300980273720418394550895 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G005082P02AtanH4 : Rat := ((3319758142364443594090223 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G005082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P02AtanP1 : Rat := ((531984619531848483529 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G005082P02AtanP2 : Rat := ((283007635418445587034668490334096984293841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G005082P02AtanP3 : Rat := ((150555709252689862915297851440480387432037264089870466784644889 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G005082P02AtanP4 : Rat := ((80093321705139817100833094225734617348976154589647531488997162454419039837430533281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G005082P02AtanP5 : Rat := ((42608415274350747631795330424263032851999592282510805382750571065436633974628126108701272756381614828649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G005082P02AtanP6 : Rat := ((22667021588580484000503116759748412437403256698317142215705375311651073429646218940269607904742496910377352253564149833822321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G005082P02AtanH6_exact : hsum (-q11EdgeS001G005082P02AtanDown ^ 2) 6 0 = q11EdgeS001G005082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge8 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (-531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082P02AtanH5_exact : hsum (-q11EdgeS001G005082P02AtanDown ^ 2) 5 1 = q11EdgeS001G005082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge8 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (-531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-531984619531848483529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH6)) = q11EdgeS001G005082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P02AtanDown ^ 2) 5 0 q11EdgeS001G005082P02AtanH6 q11EdgeS001G005082P02AtanH5 q11EdgeS001G005082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2cbd844fce322444 : q11EdgeS001G005082P02AtanH4 = N3.frac (3319758142364443594090223) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanH4_exact : hsum (-q11EdgeS001G005082P02AtanDown ^ 2) 4 2 = q11EdgeS001G005082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge8 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (-531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P02AtanH4 = N3.frac (3319758142364443594090223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2cbd844fce322444
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-531984619531848483529 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-531984619531848483529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH5) = N3.frac (-531984619531848483529) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-531984619531848483529 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319758142364443594090223 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH5)) = N3.frac (3319758142364443594090223) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319758142364443594090223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319758142364443594090223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH5)) = q11EdgeS001G005082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P02AtanDown ^ 2) 4 1 q11EdgeS001G005082P02AtanH5 q11EdgeS001G005082P02AtanH4 q11EdgeS001G005082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9f3c1c7aae1ac364 : q11EdgeS001G005082P02AtanH3 = N3.frac (9030678959078837274057559300980273720418394550895) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanH3_exact : hsum (-q11EdgeS001G005082P02AtanDown ^ 2) 3 3 = q11EdgeS001G005082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge8 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (-531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P02AtanH3 = N3.frac (9030678959078837274057559300980273720418394550895) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9f3c1c7aae1ac364
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P02AtanH4 = N3.frac (3319758142364443594090223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2cbd844fce322444
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-531984619531848483529 : Int) * (3319758142364443594090223 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1766060272303504618248657350246780528955436967 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH4) = N3.frac (-1766060272303504618248657350246780528955436967) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1766060272303504618248657350246780528955436967 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9030678959078837274057559300980273720418394550895 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH4)) = N3.frac (9030678959078837274057559300980273720418394550895) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9030678959078837274057559300980273720418394550895 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9030678959078837274057559300980273720418394550895 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH4)) = q11EdgeS001G005082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P02AtanDown ^ 2) 3 2 q11EdgeS001G005082P02AtanH4 q11EdgeS001G005082P02AtanH3 q11EdgeS001G005082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_26307f5b69c04fb4 : q11EdgeS001G005082P02AtanH2 = N3.frac (19107619961752643695030014064633084702551684870820824497164040634573106237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanH2_exact : hsum (-q11EdgeS001G005082P02AtanDown ^ 2) 2 4 = q11EdgeS001G005082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge8 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (-531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P02AtanH2 = N3.frac (19107619961752643695030014064633084702551684870820824497164040634573106237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_26307f5b69c04fb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P02AtanH3 = N3.frac (9030678959078837274057559300980273720418394550895) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9f3c1c7aae1ac364
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-531984619531848483529 : Int) * (9030678959078837274057559300980273720418394550895 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4804182310159824747825837119765970328557840007097406749295302759708455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH3) = N3.frac (-4804182310159824747825837119765970328557840007097406749295302759708455) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4804182310159824747825837119765970328557840007097406749295302759708455 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19107619961752643695030014064633084702551684870820824497164040634573106237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH3)) = N3.frac (19107619961752643695030014064633084702551684870820824497164040634573106237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19107619961752643695030014064633084702551684870820824497164040634573106237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19107619961752643695030014064633084702551684870820824497164040634573106237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH3)) = q11EdgeS001G005082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P02AtanDown ^ 2) 2 3 q11EdgeS001G005082P02AtanH3 q11EdgeS001G005082P02AtanH2 q11EdgeS001G005082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4882a385d2201fd5 : q11EdgeS001G005082P02AtanH1 = N3.frac (9626807799785781402376814451626212105480474460331639287236824502533881362302589546445475516500507) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanH1_exact : hsum (-q11EdgeS001G005082P02AtanDown ^ 2) 1 5 = q11EdgeS001G005082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge8 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (-531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P02AtanH1 = N3.frac (9626807799785781402376814451626212105480474460331639287236824502533881362302589546445475516500507) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4882a385d2201fd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P02AtanH2 = N3.frac (19107619961752643695030014064633084702551684870820824497164040634573106237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_26307f5b69c04fb4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-531984619531848483529 : Int) * (19107619961752643695030014064633084702551684870820824497164040634573106237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-10164959935512133428849886755946849074696333894665202172679626507774041121784810103435461670373 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH2) = N3.frac (-10164959935512133428849886755946849074696333894665202172679626507774041121784810103435461670373) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-10164959935512133428849886755946849074696333894665202172679626507774041121784810103435461670373 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9626807799785781402376814451626212105480474460331639287236824502533881362302589546445475516500507 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH2)) = N3.frac (9626807799785781402376814451626212105480474460331639287236824502533881362302589546445475516500507) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9626807799785781402376814451626212105480474460331639287236824502533881362302589546445475516500507 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9626807799785781402376814451626212105480474460331639287236824502533881362302589546445475516500507 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH2)) = q11EdgeS001G005082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P02AtanDown ^ 2) 1 4 q11EdgeS001G005082P02AtanH2 q11EdgeS001G005082P02AtanH1 q11EdgeS001G005082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_677e84e82792e39d : q11EdgeS001G005082P02AtanH0 = N3.frac (8732667580427764439784498000387455333314808549964452402812700634658445365079747526504165476708452788009841897465529866957) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanH0_exact : hsum (-q11EdgeS001G005082P02AtanDown ^ 2) 0 6 = q11EdgeS001G005082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge8 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (-531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P02AtanH0 = N3.frac (8732667580427764439784498000387455333314808549964452402812700634658445365079747526504165476708452788009841897465529866957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_677e84e82792e39d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P02AtanH1 = N3.frac (9626807799785781402376814451626212105480474460331639287236824502533881362302589546445475516500507) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4882a385d2201fd5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-531984619531848483529 : Int) * (9626807799785781402376814451626212105480474460331639287236824502533881362302589546445475516500507 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-5121313684675270330501932220392464099674430653965050271512910667085894967473898683062207974826104495435925664909649203 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH1) = N3.frac (-5121313684675270330501932220392464099674430653965050271512910667085894967473898683062207974826104495435925664909649203) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-5121313684675270330501932220392464099674430653965050271512910667085894967473898683062207974826104495435925664909649203 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732667580427764439784498000387455333314808549964452402812700634658445365079747526504165476708452788009841897465529866957 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH1)) = N3.frac (8732667580427764439784498000387455333314808549964452402812700634658445365079747526504165476708452788009841897465529866957) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732667580427764439784498000387455333314808549964452402812700634658445365079747526504165476708452788009841897465529866957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732667580427764439784498000387455333314808549964452402812700634658445365079747526504165476708452788009841897465529866957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P02AtanDown ^ 2)) * q11EdgeS001G005082P02AtanH1)) = q11EdgeS001G005082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P02AtanDown ^ 2) 0 5 q11EdgeS001G005082P02AtanH1 q11EdgeS001G005082P02AtanH0 q11EdgeS001G005082P02AtanH1_exact hBridge33
theorem q11EdgeS001G005082P02AtanP0_exact : (q11EdgeS001G005082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G005082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3731d87b905c5af5 : q11EdgeS001G005082P02AtanP1 = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanP1_exact : (q11EdgeS001G005082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G005082P02AtanP1 = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3731d87b905c5af5
  have hBridge2 : q11EdgeS001G005082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge10 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (531984619531848483529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P02AtanP0 * (q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (531984619531848483529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (531984619531848483529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P02AtanP0 * (q11EdgeS001G005082P02AtanDown ^ 2)) = q11EdgeS001G005082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P02AtanDown ^ 2) 0 q11EdgeS001G005082P02AtanP0 q11EdgeS001G005082P02AtanP1 q11EdgeS001G005082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a63a5aa7be6ec033 : q11EdgeS001G005082P02AtanP2 = N3.frac (283007635418445587034668490334096984293841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanP2_exact : (q11EdgeS001G005082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G005082P02AtanP2 = N3.frac (283007635418445587034668490334096984293841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a63a5aa7be6ec033
  have hBridge2 : q11EdgeS001G005082P02AtanP1 = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3731d87b905c5af5
  have hBridge3 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge10 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (531984619531848483529 : Int) * (531984619531848483529 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (283007635418445587034668490334096984293841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P02AtanP1 * (q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (283007635418445587034668490334096984293841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (283007635418445587034668490334096984293841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (283007635418445587034668490334096984293841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P02AtanP1 * (q11EdgeS001G005082P02AtanDown ^ 2)) = q11EdgeS001G005082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P02AtanDown ^ 2) 1 q11EdgeS001G005082P02AtanP1 q11EdgeS001G005082P02AtanP2 q11EdgeS001G005082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2c4530dfdedd004c : q11EdgeS001G005082P02AtanP3 = N3.frac (150555709252689862915297851440480387432037264089870466784644889) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanP3_exact : (q11EdgeS001G005082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G005082P02AtanP3 = N3.frac (150555709252689862915297851440480387432037264089870466784644889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2c4530dfdedd004c
  have hBridge2 : q11EdgeS001G005082P02AtanP2 = N3.frac (283007635418445587034668490334096984293841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a63a5aa7be6ec033
  have hBridge3 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge10 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (283007635418445587034668490334096984293841 : Int) * (531984619531848483529 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (150555709252689862915297851440480387432037264089870466784644889 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P02AtanP2 * (q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (150555709252689862915297851440480387432037264089870466784644889) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150555709252689862915297851440480387432037264089870466784644889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (150555709252689862915297851440480387432037264089870466784644889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P02AtanP2 * (q11EdgeS001G005082P02AtanDown ^ 2)) = q11EdgeS001G005082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P02AtanDown ^ 2) 2 q11EdgeS001G005082P02AtanP2 q11EdgeS001G005082P02AtanP3 q11EdgeS001G005082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6c1fff38905ac377 : q11EdgeS001G005082P02AtanP4 = N3.frac (80093321705139817100833094225734617348976154589647531488997162454419039837430533281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanP4_exact : (q11EdgeS001G005082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G005082P02AtanP4 = N3.frac (80093321705139817100833094225734617348976154589647531488997162454419039837430533281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6c1fff38905ac377
  have hBridge2 : q11EdgeS001G005082P02AtanP3 = N3.frac (150555709252689862915297851440480387432037264089870466784644889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2c4530dfdedd004c
  have hBridge3 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge10 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150555709252689862915297851440480387432037264089870466784644889 : Int) * (531984619531848483529 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (80093321705139817100833094225734617348976154589647531488997162454419039837430533281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P02AtanP3 * (q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (80093321705139817100833094225734617348976154589647531488997162454419039837430533281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80093321705139817100833094225734617348976154589647531488997162454419039837430533281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (80093321705139817100833094225734617348976154589647531488997162454419039837430533281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P02AtanP3 * (q11EdgeS001G005082P02AtanDown ^ 2)) = q11EdgeS001G005082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P02AtanDown ^ 2) 3 q11EdgeS001G005082P02AtanP3 q11EdgeS001G005082P02AtanP4 q11EdgeS001G005082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1bfc03cfa264b46a : q11EdgeS001G005082P02AtanP5 = N3.frac (42608415274350747631795330424263032851999592282510805382750571065436633974628126108701272756381614828649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanP5_exact : (q11EdgeS001G005082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G005082P02AtanP5 = N3.frac (42608415274350747631795330424263032851999592282510805382750571065436633974628126108701272756381614828649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1bfc03cfa264b46a
  have hBridge2 : q11EdgeS001G005082P02AtanP4 = N3.frac (80093321705139817100833094225734617348976154589647531488997162454419039837430533281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6c1fff38905ac377
  have hBridge3 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge10 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80093321705139817100833094225734617348976154589647531488997162454419039837430533281 : Int) * (531984619531848483529 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (42608415274350747631795330424263032851999592282510805382750571065436633974628126108701272756381614828649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P02AtanP4 * (q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (42608415274350747631795330424263032851999592282510805382750571065436633974628126108701272756381614828649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42608415274350747631795330424263032851999592282510805382750571065436633974628126108701272756381614828649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (42608415274350747631795330424263032851999592282510805382750571065436633974628126108701272756381614828649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P02AtanP4 * (q11EdgeS001G005082P02AtanDown ^ 2)) = q11EdgeS001G005082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P02AtanDown ^ 2) 4 q11EdgeS001G005082P02AtanP4 q11EdgeS001G005082P02AtanP5 q11EdgeS001G005082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_093d65d17e12d8d3 : q11EdgeS001G005082P02AtanP6 = N3.frac (22667021588580484000503116759748412437403256698317142215705375311651073429646218940269607904742496910377352253564149833822321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanP6_exact : (q11EdgeS001G005082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G005082P02AtanP6 = N3.frac (22667021588580484000503116759748412437403256698317142215705375311651073429646218940269607904742496910377352253564149833822321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_093d65d17e12d8d3
  have hBridge2 : q11EdgeS001G005082P02AtanP5 = N3.frac (42608415274350747631795330424263032851999592282510805382750571065436633974628126108701272756381614828649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1bfc03cfa264b46a
  have hBridge3 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23064791773 : Int) * (23064791773 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (531984619531848483529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P02AtanDown ^ 2) = (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanDown) := pow_two q11EdgeS001G005082P02AtanDown
  have hBridge10 : (q11EdgeS001G005082P02AtanDown ^ 2) = N3.frac (531984619531848483529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42608415274350747631795330424263032851999592282510805382750571065436633974628126108701272756381614828649 : Int) * (531984619531848483529 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (22667021588580484000503116759748412437403256698317142215705375311651073429646218940269607904742496910377352253564149833822321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P02AtanP5 * (q11EdgeS001G005082P02AtanDown ^ 2)) = N3.frac (22667021588580484000503116759748412437403256698317142215705375311651073429646218940269607904742496910377352253564149833822321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22667021588580484000503116759748412437403256698317142215705375311651073429646218940269607904742496910377352253564149833822321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (22667021588580484000503116759748412437403256698317142215705375311651073429646218940269607904742496910377352253564149833822321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P02AtanP5 * (q11EdgeS001G005082P02AtanDown ^ 2)) = q11EdgeS001G005082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P02AtanDown ^ 2) 5 q11EdgeS001G005082P02AtanP5 q11EdgeS001G005082P02AtanP6 q11EdgeS001G005082P02AtanP5_exact hBridge19
def q11EdgeS001G005082P02AtanSeries : QI := ⟨((791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947 : Rat) / (45045 * 2 ^ 507)), ((791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G005082P02AtanShifted : QI := ⟨((791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947 : Rat) / (45045 * 2 ^ 507)), ((791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G005082P02AtanPositive : QI := ⟨((550369026143721149061160490058879527101800293220342103596250748590537640333188087562407639999860506715954931227837915717099132525784641377058186349086081373341764397757471 : Rat) / (859165191650390625 * 2 ^ 507)), ((550369026144048553635424028115291609261546991714353684141745327168699308720046373208382413782105542195819108347113694357450978391077372457067913855231607768553094763056097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G005082P02AtanValue : QI := ⟨((1681006279685 : Rat) / 1099511627776), ((1681006279687 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bec00e17a7e4de74 : q11EdgeS001G005082P02AtanSeries.lo = N3.frac (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a87064c154b21130 : q11EdgeS001G005082P02AtanSeries.hi = N3.frac (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanSeries_exact : atser q11EdgeS001G005082P02AtanRatio = q11EdgeS001G005082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082P02AtanRatio q11EdgeS001G005082P02AtanDown q11EdgeS001G005082P02AtanUp q11EdgeS001G005082P02AtanH0 q11EdgeS001G005082P02AtanP6 q11EdgeS001G005082P02AtanSeries
    q11EdgeS001G005082P02AtanDown_exact q11EdgeS001G005082P02AtanUp_exact q11EdgeS001G005082P02AtanH0_exact q11EdgeS001G005082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P02AtanDown = N3.frac (23064791773) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G005082P02AtanUp = N3.frac (46129583547) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082P02AtanH0 = N3.frac (8732667580427764439784498000387455333314808549964452402812700634658445365079747526504165476708452788009841897465529866957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_677e84e82792e39d
  have hBridge7 : q11EdgeS001G005082P02AtanP6 = N3.frac (22667021588580484000503116759748412437403256698317142215705375311651073429646218940269607904742496910377352253564149833822321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_093d65d17e12d8d3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (23064791773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23064791773 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23064791773 : Int) * (8732667580427764439784498000387455333314808549964452402812700634658445365079747526504165476708452788009841897465529866957 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (201417159365394117071523443372271530584244369062290161222844459658181989321461342238230375337415744984448314439693662826475598144761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanH0) = N3.frac (201417159365394117071523443372271530584244369062290161222844459658181989321461342238230375337415744984448314439693662826475598144761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23064791773 : Int) * (22667021588580484000503116759748412437403256698317142215705375311651073429646218940269607904742496910377352253564149833822321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (522810133054704538123162415301103600736029512578752364721672331880046989486723004914087230803240510421949472583529413014884386544565133 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanP6) = N3.frac (522810133054704538123162415301103600736029512578752364721672331880046989486723004914087230803240510421949472583529413014884386544565133) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (522810133054704538123162415301103600736029512578752364721672331880046989486723004914087230803240510421949472583529413014884386544565133 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (522810133054704538123162415301103600736029512578752364721672331880046989486723004914087230803240510421949472583529413014884386544565133 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanP6) / (13 : Rat)) = N3.frac (522810133054704538123162415301103600736029512578752364721672331880046989486723004914087230803240510421949472583529413014884386544565133) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((201417159365394117071523443372271530584244369062290161222844459658181989321461342238230375337415744984448314439693662826475598144761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (522810133054704538123162415301103600736029512578752364721672331880046989486723004914087230803240510421949472583529413014884386544565133 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanH0) - ((q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanP6) / (13 : Rat))) = N3.frac (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((201417159365394117071523443372271530584244369062290161222844459658181989321461342238230375337415744984448314439693662826475598144761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (522810133054704538123162415301103600736029512578752364721672331880046989486723004914087230803240510421949472583529413014884386544565133 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (791369814528343265241922703642728045153630863807911002505731621466367834059095993792671176489382265089228795872199265106948866961575173012229907398806603637 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanH0) + ((q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanP6) / (13 : Rat))) = N3.frac (791369814528343265241922703642728045153630863807911002505731621466367834059095993792671176489382265089228795872199265106948866961575173012229907398806603637) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46129583547 : Int) * 549755813888 - (23064791773 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G005082P02AtanUp - q11EdgeS001G005082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((791369814528343265241922703642728045153630863807911002505731621466367834059095993792671176489382265089228795872199265106948866961575173012229907398806603637 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanH0) + ((q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P02AtanUp - q11EdgeS001G005082P02AtanDown)) = N3.frac (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082P02AtanSeries.lo = N3.frac (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bec00e17a7e4de74
  have hBridge52 : q11EdgeS001G005082P02AtanSeries.hi = N3.frac (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a87064c154b21130
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanH0) - ((q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanP6) / (13 : Rat))) = q11EdgeS001G005082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanH0) + ((q11EdgeS001G005082P02AtanDown * q11EdgeS001G005082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P02AtanUp - q11EdgeS001G005082P02AtanDown)) = q11EdgeS001G005082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2db144f9edb406dd : q11EdgeS001G005082P02AtanShifted.lo = N3.frac (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a12e0e07db14255 : q11EdgeS001G005082P02AtanShifted.hi = N3.frac (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanShifted_exact : atanS q11EdgeS001G005082P02AtanReduced = q11EdgeS001G005082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082P02AtanReduced q11EdgeS001G005082P02AtanRatio q11EdgeS001G005082P02AtanIndex q11EdgeS001G005082P02AtanSeries q11EdgeS001G005082P02AtanShifted
    q11EdgeS001G005082P02AtanIndex_exact q11EdgeS001G005082P02AtanRatio_exact q11EdgeS001G005082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P02AtanSeries.lo = N3.frac (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bec00e17a7e4de74
  have hBridge5 : q11EdgeS001G005082P02AtanSeries.hi = N3.frac (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a87064c154b21130
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082P02AtanSeries.lo) = N3.frac (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082P02AtanSeries.hi) = N3.frac (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082P02AtanShifted.lo = N3.frac (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2db144f9edb406dd
  have hBridge17 : q11EdgeS001G005082P02AtanShifted.hi = N3.frac (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a12e0e07db14255
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082P02AtanSeries.lo) = q11EdgeS001G005082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082P02AtanSeries.hi) = q11EdgeS001G005082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_804eb0503cc31597 : q11EdgeS001G005082P02AtanPositive.lo = N3.frac (550369026143721149061160490058879527101800293220342103596250748590537640333188087562407639999860506715954931227837915717099132525784641377058186349086081373341764397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96c0c6a7afe187e4 : q11EdgeS001G005082P02AtanPositive.hi = N3.frac (550369026144048553635424028115291609261546991714353684141745327168699308720046373208382413782105542195819108347113694357450978391077372457067913855231607768553094763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P02AtanPositive_exact : atanP q11EdgeS001G005082P02AtanMagnitude = q11EdgeS001G005082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082P02AtanMagnitude q11EdgeS001G005082P02AtanReduced q11EdgeS001G005082P02AtanShifted q11EdgeS001G005082P02AtanPositive
    q11EdgeS001G005082P02AtanReduced_exact q11EdgeS001G005082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P02AtanMagnitude = N3.frac (9528037472185589106581) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (1 : Int) * 399745113650000000000 < (9528037472185589106581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9128292358535589106580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082P02AtanShifted.lo = N3.frac (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2db144f9edb406dd
  have hBridge24 : q11EdgeS001G005082P02AtanShifted.hi = N3.frac (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a12e0e07db14255
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (791369814545508690467628742468727074354806788642193913069250130437370119855766510147057937031169275393488438919183445296446396420599276291584587673662785397 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (550369026143721149061160490058879527101800293220342103596250748590537640333188087562407639999860506715954931227837915717099132525784641377058186349086081373341764397757471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P02AtanShifted.hi) = N3.frac (550369026143721149061160490058879527101800293220342103596250748590537640333188087562407639999860506715954931227837915717099132525784641377058186349086081373341764397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (791369814528343261618848481573625595960115325771263049405047099295613946537906733863945539346391841034604286405742527882839021957716340819081108644970231947 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (550369026144048553635424028115291609261546991714353684141745327168699308720046373208382413782105542195819108347113694357450978391077372457067913855231607768553094763056097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P02AtanShifted.lo) = N3.frac (550369026144048553635424028115291609261546991714353684141745327168699308720046373208382413782105542195819108347113694357450978391077372457067913855231607768553094763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082P02AtanPositive.lo = N3.frac (550369026143721149061160490058879527101800293220342103596250748590537640333188087562407639999860506715954931227837915717099132525784641377058186349086081373341764397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_804eb0503cc31597
  have hBridge46 : q11EdgeS001G005082P02AtanPositive.hi = N3.frac (550369026144048553635424028115291609261546991714353684141745327168699308720046373208382413782105542195819108347113694357450978391077372457067913855231607768553094763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96c0c6a7afe187e4
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (550369026143721149061160490058879527101800293220342103596250748590537640333188087562407639999860506715954931227837915717099132525784641377058186349086081373341764397757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (550369026143721149061160490058879527101800293220342103596250748590537640333188087562407639999860506715954931227837915717099132525784641377058186349086081373341764397757471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P02AtanShifted.hi) = q11EdgeS001G005082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (550369026144048553635424028115291609261546991714353684141745327168699308720046373208382413782105542195819108347113694357450978391077372457067913855231607768553094763056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (550369026144048553635424028115291609261546991714353684141745327168699308720046373208382413782105542195819108347113694357450978391077372457067913855231607768553094763056097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P02AtanShifted.lo) = q11EdgeS001G005082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082P02AtanValue_exact : atanI q11EdgeS001G005082P02AtanArgument = q11EdgeS001G005082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082P02AtanArgument q11EdgeS001G005082P02AtanMagnitude q11EdgeS001G005082P02AtanPositive q11EdgeS001G005082P02AtanValue
    q11EdgeS001G005082P02AtanMagnitude_exact q11EdgeS001G005082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P02AtanArgument = N3.frac (9528037472185589106581) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (0 : Int) * 399745113650000000000 ≤ (9528037472185589106581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9528037472185589106581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P02AtanPositive.lo = N3.frac (550369026143721149061160490058879527101800293220342103596250748590537640333188087562407639999860506715954931227837915717099132525784641377058186349086081373341764397757471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_804eb0503cc31597
  have hBridge10 : q11EdgeS001G005082P02AtanPositive.hi = N3.frac (550369026144048553635424028115291609261546991714353684141745327168699308720046373208382413782105542195819108347113694357450978391077372457067913855231607768553094763056097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96c0c6a7afe187e4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1681006279685 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (550369026143721149061160490058879527101800293220342103596250748590537640333188087562407639999860506715954931227837915717099132525784641377058186349086081373341764397757471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 183870434930389843885458564532175257717155971344865794695810900505693776219901846931092386611273378533698911828149429791903174379226092686987441086884945742201263275114496 rfl
  have hInt13 : (550369026143721149061160490058879527101800293220342103596250748590537640333188087562407639999860506715954931227837915717099132525784641377058186349086081373341764397757471 : Int) * 1099511627776 < ((1681006279685 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 176114623499008863474756596340869673463504773196173886559742956124897890916447189506204735724713810818990762699501799208609988025826171790764471816590254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G005082P02AtanPositive.lo) = N3.frac (1681006279685) 1099511627776 := root129_rdn_cert (1681006279685 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1681006279687 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (550369026144048553635424028115291609261546991714353684141745327168699308720046373208382413782105542195819108347113694357450978391077372457067913855231607768553094763056097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 183870512890802141335815173355672451529055940575104228897932697597575846322051994043402392435620844986695116403608325505655984496295812405504298522593087210190240871350271 rfl
  have hInt17 : (550369026144048553635424028115291609261546991714353684141745327168699308720046373208382413782105542195819108347113694357450978391077372457067913855231607768553094763056097 : Int) * 1099511627776 ≤ (1681006279687 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 176114545538596566024399987517372479651604803965935452357621159033015820814297042393894729900366344365994558124042903494857177908756452072247614380882112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G005082P02AtanPositive.hi) = N3.frac (1681006279687) 1099511627776 := root129_rup_cert (1681006279687 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082P02AtanValue.lo = N3.frac (1681006279685) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G005082P02AtanValue.hi = N3.frac (1681006279687) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681006279685 : Int) * 1099511627776 = (1681006279685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082P02AtanPositive.lo) = q11EdgeS001G005082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681006279687 : Int) * 1099511627776 = (1681006279687 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082P02AtanPositive.hi) = q11EdgeS001G005082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082P02 : EV := ⟨⟨((-152449601649 : Rat) / 274877906944), ((-9528100103 : Rat) / 17179869184)⟩, ⟨((1417187038453 : Rat) / 2199023255552), ((177148379807 : Rat) / 274877906944)⟩, ⟨((1681006279685 : Rat) / 1099511627776), ((1681006279687 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G005082P02AtU_exact : edge q11EdgeS001G005082P02U q11EdgeS001G005082Y = q11EdgeS001G005082P02 := by
  refine q11Edge082_exact q11EdgeS001G005082P02U q11EdgeS001G005082Y q11EdgeS001G005082P02LogArgument q11EdgeS001G005082P02AtanArgument q11EdgeS001G005082P02LogValue q11EdgeS001G005082P02AtanValue q11EdgeS001G005082P02
    q11EdgeS001G005082P02LogArgument_exact q11EdgeS001G005082P02AtanArgument_exact q11EdgeS001G005082P02LogValue_exact q11EdgeS001G005082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P02U = N3.frac (9528037472185589106581) (5006094321461720845000) := rfl
  have hBridge5 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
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
  have hInt17 : 0 < (5006094321461720845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006094321461720844999 rfl
  have hInt18 : (0 : Int) * 5006094321461720845000 ≤ (9528037472185589106581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9528037472185589106581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082P02LogValue.lo = N3.frac (1417187038453) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G005082P02LogValue.hi = N3.frac (177148379807) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1417187038453 : Int) * (2199023255552 : Int) = (1417187038453 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.lo) = N3.frac (1417187038453) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (177148379807 : Int) * (274877906944 : Int) = (177148379807 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.hi) = N3.frac (177148379807) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082P02AtanValue.lo = N3.frac (1681006279685) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G005082P02AtanValue.hi = N3.frac (1681006279687) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1417187038453 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-781836217099 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.lo) - (1 : Rat)) = N3.frac (-781836217099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9528037472185589106581 : Int) * (-781836217099 : Int) * (11008517832381133795920120381440000 : Int) = (-7449364773631099418752072165628519 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7449364773631099418752072165628519) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (1681006279685 : Int) * (8600404556547760778062594048 : Int) = (1049959447373506267500390625 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082P02AtanValue.lo) = N3.frac (1049959447373506267500390625) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7449364773631099418752072165628519 : Int) * 8600404556547760778062594048 + (1049959447373506267500390625 : Int) * 11008517832381133795920120381440000) * (11008517832381133795920120381440000 : Int) = (-6105416680993011396351572165628519 : Int) * 11008517832381133795920120381440000 * 8600404556547760778062594048 := rfl
  have hBridge57 : ((q11EdgeS001G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P02AtanValue.lo)) = N3.frac (-6105416680993011396351572165628519) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((177148379807 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-97729527137 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.hi) - (1 : Rat)) = N3.frac (-97729527137) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376064729047641724490015047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9528037472185589106581 : Int) * (-97729527137 : Int) * (1376064729047641724490015047680000 : Int) = (-931170596700314413291939424788597 : Int) * 5006094321461720845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.hi) - (1 : Rat))) = N3.frac (-931170596700314413291939424788597) (1376064729047641724490015047680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (1681006279687 : Int) * (8600404556547760778062594048 : Int) = (1049959447374755470980546875 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082P02AtanValue.hi) = N3.frac (1049959447374755470980546875) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376064729047641724490015047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376064729047641724490015047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-931170596700314413291939424788597 : Int) * 8600404556547760778062594048 + (1049959447374755470980546875 : Int) * 1376064729047641724490015047680000) * (1376064729047641724490015047680000 : Int) = (-763177085120353537935051924788597 : Int) * 1376064729047641724490015047680000 * 8600404556547760778062594048 := rfl
  have hBridge77 : ((q11EdgeS001G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P02AtanValue.hi)) = N3.frac (-763177085120353537935051924788597) (1376064729047641724490015047680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11008517832381133795920120381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-609798406596 : Int) * 11008517832381133795920120381440000 ≤ (-6105416680993011396351572165628519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297920841338634891669328160096256 rfl
  have hInt80 : (-6105416680993011396351572165628519 : Int) * 1099511627776 < ((-609798406596 : Int)+1) * 11008517832381133795920120381440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10710596991042498904250792221343743 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P02AtanValue.lo))) = N3.frac (-609798406596) 1099511627776 := root129_rdn_cert (-609798406596 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376064729047641724490015047680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-609798406592 : Int)-1) * 1376064729047641724490015047680000 < (-763177085120353537935051924788597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57378614784374022464709200969727 rfl
  have hInt84 : (-763177085120353537935051924788597 : Int) * 1099511627776 ≤ (-609798406592 : Int) * 1376064729047641724490015047680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1318686114263267702025305846710272 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P02AtanValue.hi))) = N3.frac (-609798406592) 1099511627776 := root129_rup_cert (-609798406592 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082P02.g.lo = N3.frac (-152449601649) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-609798406596 : Int) * 274877906944 = (-152449601649 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P02AtanValue.lo))) = q11EdgeS001G005082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082P02.g.hi = N3.frac (-9528100103) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-609798406592 : Int) * 17179869184 = (-9528100103 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P02AtanValue.hi))) = q11EdgeS001G005082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082P02.l.lo = N3.frac (1417187038453) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1417187038453 : Int) * 2199023255552 = (1417187038453 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.lo) = q11EdgeS001G005082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082P02.l.hi = N3.frac (177148379807) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (177148379807 : Int) * 274877906944 = (177148379807 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P02LogValue.hi) = q11EdgeS001G005082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082P02.a.lo = N3.frac (1681006279685) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1681006279685 : Int) * 1099511627776 = (1681006279685 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G005082P02AtanValue.lo = q11EdgeS001G005082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082P02.a.hi = N3.frac (1681006279687) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1681006279687 : Int) * 1099511627776 = (1681006279687 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G005082P02AtanValue.hi = q11EdgeS001G005082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082P02_exact : edge (q11EdgeS001G005082X - pinnedEdge 2) q11EdgeS001G005082Y = q11EdgeS001G005082P02 := by
  rw [q11EdgeS001G005082P02U_exact]
  exact q11EdgeS001G005082P02AtU_exact

end Li2Lean.P0.Q11Data
end
