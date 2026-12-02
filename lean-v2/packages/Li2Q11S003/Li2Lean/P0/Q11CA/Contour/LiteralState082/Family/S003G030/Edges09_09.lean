/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G030.Coordinates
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
def q11EdgeS003G030082F00U : Rat := ((890790727356699981 : Rat) / 316118710728845000)
def q11EdgeS003G030082F00LogArgument : Rat := ((811020881321635101536418891070400361 : Rat) / 99931039272867182911115034025000000)
def q11EdgeS003G030082F00AtanArgument : Rat := ((42418606064604761 : Rat) / 6301704296875000)
theorem q11EdgeS003G030082F00U_exact : q11EdgeS003G030082X + frequencyEdge 0 = q11EdgeS003G030082F00U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 2 + (1 : Int) * 316118710728845000) * (316118710728845000 : Int) = (890790727356699981 : Int) * 316118710728845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G030082X + frequencyEdge 0) = N3.frac (890790727356699981) (316118710728845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082F00U = N3.frac (890790727356699981) (316118710728845000) := rfl
  have hInt9 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (890790727356699981 : Int) * 316118710728845000 = (890790727356699981 : Int) * 316118710728845000 := rfl
  have hBridge12 : (q11EdgeS003G030082X + frequencyEdge 0) = q11EdgeS003G030082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082F00LogArgument_exact : q11EdgeS003G030082F00U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082F00LogArgument := by
  have hBridge1 : q11EdgeS003G030082F00U = N3.frac (890790727356699981) (316118710728845000) := rfl
  have hInt2 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (890790727356699981 : Int) * (890790727356699981 : Int) * (99931039272867182911115034025000000 : Int) = (793508119944678599918987250445400361 : Int) * 316118710728845000 * 316118710728845000 := rfl
  have hBridge6 : (q11EdgeS003G030082F00U * q11EdgeS003G030082F00U) = N3.frac (793508119944678599918987250445400361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00U ^ 2) = (q11EdgeS003G030082F00U * q11EdgeS003G030082F00U) := pow_two q11EdgeS003G030082F00U
  have hBridge8 : (q11EdgeS003G030082F00U ^ 2) = N3.frac (793508119944678599918987250445400361) (99931039272867182911115034025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt10 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26467158046875 : Int) * (26467158046875 : Int) * (3997241570914687316444601361 : Int) = (700510455078260064697265625 : Int) * 63223742145769 * 63223742145769 := rfl
  have hBridge14 : (q11EdgeS003G030082Y * q11EdgeS003G030082Y) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G030082Y ^ 2) = (q11EdgeS003G030082Y * q11EdgeS003G030082Y) := pow_two q11EdgeS003G030082Y
  have hBridge16 : (q11EdgeS003G030082Y ^ 2) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := hBridge15.trans hBridge14
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((793508119944678599918987250445400361 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 99931039272867182911115034025000000) * (99931039272867182911115034025000000 : Int) = (811020881321635101536418891070400361 : Int) * 99931039272867182911115034025000000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082F00U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (811020881321635101536418891070400361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082F00LogArgument = N3.frac (811020881321635101536418891070400361) (99931039272867182911115034025000000) := rfl
  have hInt23 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (811020881321635101536418891070400361 : Int) * 99931039272867182911115034025000000 = (811020881321635101536418891070400361 : Int) * 99931039272867182911115034025000000 := rfl
  have hBridge26 : ((q11EdgeS003G030082F00U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082F00AtanArgument_exact : q11EdgeS003G030082F00U / q11EdgeS003G030082Y = q11EdgeS003G030082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G030082F00U = N3.frac (890790727356699981) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6301704296875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (890790727356699981 : Int) * 63223742145769 * (6301704296875000 : Int) = (42418606064604761 : Int) * 316118710728845000 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082F00U / q11EdgeS003G030082Y) = N3.frac (42418606064604761) (6301704296875000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082F00AtanArgument = N3.frac (42418606064604761) (6301704296875000) := rfl
  have hInt10 : (6301704296875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6301704296875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (42418606064604761 : Int) * 6301704296875000 = (42418606064604761 : Int) * 6301704296875000 := rfl
  have hBridge13 : (q11EdgeS003G030082F00U / q11EdgeS003G030082Y) = q11EdgeS003G030082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082F00LogK : Int := 3
def q11EdgeS003G030082F00LogDown : Rat := ((557713909431 : Rat) / 549755813888)
def q11EdgeS003G030082F00LogUp : Rat := ((1115427818863 : Rat) / 1099511627776)
def q11EdgeS003G030082F00LogY : Rat := ((7958095543 : Rat) / 1107469723319)
theorem q11EdgeS003G030082F00LogK_exact : logRed q11EdgeS003G030082F00LogArgument = q11EdgeS003G030082F00LogK := by
  have hBridge1 : q11EdgeS003G030082F00LogArgument = N3.frac (811020881321635101536418891070400361) (99931039272867182911115034025000000) := rfl
  have hInt2 : (99931039272867182911115034025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (48853972807614878434391639905633241 : Int) * 811020881321635101536418891070400361 + (-396489342758720688455478244405984844 : Int) * 99931039272867182911115034025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082F00LogArgument.num = (811020881321635101536418891070400361 : Int) ∧ q11EdgeS003G030082F00LogArgument.den = (99931039272867182911115034025000000 : Nat) := N3.canonical hInt2 (48853972807614878434391639905633241) (-396489342758720688455478244405984844) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 119 ≤ 811020881321635101536418891070400361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (811020881321635101536418891070400361 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 811020881321635101536418891070400361 = 119 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 99931039272867182911115034025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99931039272867182911115034025000000 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99931039272867182911115034025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (799448314182937463288920272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (811020881321635101536418891070400361 : Int) * 1 * (799448314182937463288920272200000000 : Int) = (811020881321635101536418891070400361 : Int) * 99931039272867182911115034025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082F00LogArgument / pow2z (3 : Int)) = N3.frac (811020881321635101536418891070400361) (799448314182937463288920272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (799448314182937463288920272200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799448314182937463288920272199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (811020881321635101536418891070400361 : Int) * 3 ≤ (4 : Int) * 799448314182937463288920272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764730612766844548546424415588798917 rfl
  have hBridge42 : (q11EdgeS003G030082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (799448314182937463288920272200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799448314182937463288920272199999999 rfl
  have hInt45 : (2 : Int) * 799448314182937463288920272200000000 ≤ (811020881321635101536418891070400361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 834166015599030378031416128811201083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G030082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (119 : Int) - 116 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G030082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 811020881321635101536418891070400361 : Int) - (Nat.log2 99931039272867182911115034025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G030082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G030082F00LogDown_exact : rdn (q11EdgeS003G030082F00LogArgument / pow2z q11EdgeS003G030082F00LogK) = q11EdgeS003G030082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G030082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G030082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F00LogArgument = N3.frac (811020881321635101536418891070400361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799448314182937463288920272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (811020881321635101536418891070400361 : Int) * 1 * (799448314182937463288920272200000000 : Int) = (811020881321635101536418891070400361 : Int) * 99931039272867182911115034025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F00LogArgument / pow2z q11EdgeS003G030082F00LogK) = N3.frac (811020881321635101536418891070400361) (799448314182937463288920272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (799448314182937463288920272200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1115427818862 : Int) * 799448314182937463288920272200000000 ≤ (811020881321635101536418891070400361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300290363699437315551397698728027136 rfl
  have hInt18 : (811020881321635101536418891070400361 : Int) * 1099511627776 < ((1115427818862 : Int)+1) * 799448314182937463288920272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499157950483500147737522573471972863 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082F00LogArgument / pow2z q11EdgeS003G030082F00LogK)) = N3.frac (1115427818862) 1099511627776 := root129_rdn_cert (1115427818862 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082F00LogDown = N3.frac (557713909431) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1115427818862 : Int) * 549755813888 = (557713909431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082F00LogArgument / pow2z q11EdgeS003G030082F00LogK)) = q11EdgeS003G030082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082F00LogUp_exact : rup (q11EdgeS003G030082F00LogArgument / pow2z q11EdgeS003G030082F00LogK) = q11EdgeS003G030082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G030082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G030082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F00LogArgument = N3.frac (811020881321635101536418891070400361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799448314182937463288920272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (811020881321635101536418891070400361 : Int) * 1 * (799448314182937463288920272200000000 : Int) = (811020881321635101536418891070400361 : Int) * 99931039272867182911115034025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F00LogArgument / pow2z q11EdgeS003G030082F00LogK) = N3.frac (811020881321635101536418891070400361) (799448314182937463288920272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (799448314182937463288920272200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1115427818863 : Int)-1) * 799448314182937463288920272200000000 < (811020881321635101536418891070400361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300290363699437315551397698728027135 rfl
  have hInt18 : (811020881321635101536418891070400361 : Int) * 1099511627776 ≤ (1115427818863 : Int) * 799448314182937463288920272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499157950483500147737522573471972864 rfl
  have hBridge19 : (rup (q11EdgeS003G030082F00LogArgument / pow2z q11EdgeS003G030082F00LogK)) = N3.frac (1115427818863) 1099511627776 := root129_rup_cert (1115427818863 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082F00LogUp = N3.frac (1115427818863) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1115427818863 : Int) * 1099511627776 = (1115427818863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082F00LogArgument / pow2z q11EdgeS003G030082F00LogK)) = q11EdgeS003G030082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082F00LogY_exact : logCoordinate q11EdgeS003G030082F00LogDown = q11EdgeS003G030082F00LogY := by
  have hBridge1 : q11EdgeS003G030082F00LogDown = N3.frac (557713909431) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((557713909431 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (7958095543 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082F00LogDown - (1 : Rat)) = N3.frac (7958095543) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((557713909431 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1107469723319 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082F00LogDown + (1 : Rat)) = N3.frac (1107469723319) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7958095543 : Int) * 549755813888 * (1107469723319 : Int) = (7958095543 : Int) * 549755813888 * (1107469723319 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082F00LogDown - (1 : Rat)) / (q11EdgeS003G030082F00LogDown + (1 : Rat))) = N3.frac (7958095543) (1107469723319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082F00LogDown = ((q11EdgeS003G030082F00LogDown - (1 : Rat)) / (q11EdgeS003G030082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082F00LogDown = N3.frac (7958095543) (1107469723319) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt23 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7958095543 : Int) * 1107469723319 = (7958095543 : Int) * 1107469723319 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082F00LogDown = q11EdgeS003G030082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082F00LogH0 : Rat := ((9616772333687429437950681263919789910157522547737169685207972146632938051852675388419965460785841071570671454816238335770668 : Rat) / 9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465)
def q11EdgeS003G030082F00LogH1 : Rat := ((2613667491062693090980067971158805310425574840792376141575591298882528476317323411784549285580707747 : Rat) / 7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065)
def q11EdgeS003G030082F00LogH2 : Rat := ((1278616855765692875420484980098623579147391802214836785602355517613907501408 : Rat) / 6392848481765379512184242338427647043910892537786655524023731367771527020665)
def q11EdgeS003G030082F00LogH3 : Rat := ((148929278354535401716348810683380944001852167561295 : Rat) / 1042463079814703476861005419605833652832856408080853)
def q11EdgeS003G030082F00LogH4 : Rat := ((13491951050312930184317012 : Rat) / 121422429618757978825200339)
def q11EdgeS003G030082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082F00LogP1 : Rat := ((63331284671516464849 : Rat) / 1226489188068262412375761)
def q11EdgeS003G030082F00LogP2 : Rat := ((4010851618144656342990434795298252592801 : Rat) / 1504275728448345565455996276487494448532260329121)
def q11EdgeS003G030082F00LogP3 : Rat := ((254012385603931683590719527049436694418542034188775826952049 : Rat) / 1844977916815405342621714960585179522052205638610867395100643973382836081)
def q11EdgeS003G030082F00LogP4 : Rat := ((16086930702773608178695222172058356722752861125906707904191108430702519117025601 : Rat) / 2262845467198800687944794647621087030570945308241602588590100985963193321749581498371995240632641)
def q11EdgeS003G030082F00LogP5 : Rat := ((1018805987828313803067042388155413724569241641968531982554482259897674481999973303225556511349599249 : Rat) / 2775355499788604980755798670253992714596419331851090614253595274524773177996297607229525743466783428173371784205453814801)
def q11EdgeS003G030082F00LogP6 : Rat := ((64522292040200480016621540308519820964350314415888740785789711701720701265064005887775191372733530696761949641345298401 : Rat) / 3403943513536512756115841161428969674674987953491636410975362289047735794378266904130919854606054361847524784411823394403243007545743090915438561)
theorem q11EdgeS003G030082F00LogH6_exact : hsum (q11EdgeS003G030082F00LogY ^ 2) 6 0 = q11EdgeS003G030082F00LogH6 := by
  have hBridge1 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt2 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge6 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge8 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082F00LogH5_exact : hsum (q11EdgeS003G030082F00LogY ^ 2) 5 1 = q11EdgeS003G030082F00LogH5 := by
  have hBridge1 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt2 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge6 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge8 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63331284671516464849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1226489188068262412375761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH6)) = q11EdgeS003G030082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F00LogY ^ 2) 5 0 q11EdgeS003G030082F00LogH6 q11EdgeS003G030082F00LogH5 q11EdgeS003G030082F00LogH6_exact hBridge32
theorem q11EdgeS003G030082F00LogH4_exact : hsum (q11EdgeS003G030082F00LogY ^ 2) 4 2 = q11EdgeS003G030082F00LogH4 := by
  have hBridge1 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt2 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge6 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge8 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F00LogH4 = N3.frac (13491951050312930184317012) (121422429618757978825200339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13491381068750886536133371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63331284671516464849 : Int) * (1 : Int) * (13491381068750886536133371 : Int) = (63331284671516464849 : Int) * 1226489188068262412375761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH5) = N3.frac (63331284671516464849) (13491381068750886536133371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13491381068750886536133371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121422429618757978825200339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13491381068750886536133371 + (63331284671516464849 : Int) * 9) * (121422429618757978825200339 : Int) = (13491951050312930184317012 : Int) * 9 * 13491381068750886536133371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH5)) = N3.frac (13491951050312930184317012) (121422429618757978825200339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121422429618757978825200339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121422429618757978825200339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13491951050312930184317012 : Int) * 121422429618757978825200339 = (13491951050312930184317012 : Int) * 121422429618757978825200339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH5)) = q11EdgeS003G030082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F00LogY ^ 2) 4 1 q11EdgeS003G030082F00LogH5 q11EdgeS003G030082F00LogH4 q11EdgeS003G030082F00LogH5_exact hBridge32
theorem q11EdgeS003G030082F00LogH3_exact : hsum (q11EdgeS003G030082F00LogY ^ 2) 3 3 = q11EdgeS003G030082F00LogH3 := by
  have hBridge1 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt2 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge6 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge8 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F00LogH3 = N3.frac (148929278354535401716348810683380944001852167561295) (1042463079814703476861005419605833652832856408080853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F00LogH4 = N3.frac (13491951050312930184317012) (121422429618757978825200339) := rfl
  have hInt19 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121422429618757978825200339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148923297116386210980143631372261950404693772582979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63331284671516464849 : Int) * (13491951050312930184317012 : Int) * (148923297116386210980143631372261950404693772582979 : Int) = (854462592741533743597044445570513879770711188 : Int) * 1226489188068262412375761 * 121422429618757978825200339 := rfl
  have hBridge23 : ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH4) = N3.frac (854462592741533743597044445570513879770711188) (148923297116386210980143631372261950404693772582979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148923297116386210980143631372261950404693772582979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1042463079814703476861005419605833652832856408080853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148923297116386210980143631372261950404693772582979 + (854462592741533743597044445570513879770711188 : Int) * 7) * (1042463079814703476861005419605833652832856408080853 : Int) = (148929278354535401716348810683380944001852167561295 : Int) * 7 * 148923297116386210980143631372261950404693772582979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH4)) = N3.frac (148929278354535401716348810683380944001852167561295) (1042463079814703476861005419605833652832856408080853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1042463079814703476861005419605833652832856408080853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1042463079814703476861005419605833652832856408080853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148929278354535401716348810683380944001852167561295 : Int) * 1042463079814703476861005419605833652832856408080853 = (148929278354535401716348810683380944001852167561295 : Int) * 1042463079814703476861005419605833652832856408080853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH4)) = q11EdgeS003G030082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F00LogY ^ 2) 3 2 q11EdgeS003G030082F00LogH4 q11EdgeS003G030082F00LogH3 q11EdgeS003G030082F00LogH4_exact hBridge32
theorem q11EdgeS003G030082F00LogH2_exact : hsum (q11EdgeS003G030082F00LogY ^ 2) 2 4 = q11EdgeS003G030082F00LogH2 := by
  have hBridge1 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt2 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge6 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge8 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F00LogH2 = N3.frac (1278616855765692875420484980098623579147391802214836785602355517613907501408) (6392848481765379512184242338427647043910892537786655524023731367771527020665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F00LogH3 = N3.frac (148929278354535401716348810683380944001852167561295) (1042463079814703476861005419605833652832856408080853) := rfl
  have hInt19 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1042463079814703476861005419605833652832856408080853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1278569696353075902436848467685529408782178507557331104804746273554305404133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63331284671516464849 : Int) * (148929278354535401716348810683380944001852167561295 : Int) * (1278569696353075902436848467685529408782178507557331104804746273554305404133 : Int) = (9431882523394596727302482618834073042658931501136159521848811920419455 : Int) * 1226489188068262412375761 * 1042463079814703476861005419605833652832856408080853 := rfl
  have hBridge23 : ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH3) = N3.frac (9431882523394596727302482618834073042658931501136159521848811920419455) (1278569696353075902436848467685529408782178507557331104804746273554305404133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1278569696353075902436848467685529408782178507557331104804746273554305404133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6392848481765379512184242338427647043910892537786655524023731367771527020665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1278569696353075902436848467685529408782178507557331104804746273554305404133 + (9431882523394596727302482618834073042658931501136159521848811920419455 : Int) * 5) * (6392848481765379512184242338427647043910892537786655524023731367771527020665 : Int) = (1278616855765692875420484980098623579147391802214836785602355517613907501408 : Int) * 5 * 1278569696353075902436848467685529408782178507557331104804746273554305404133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH3)) = N3.frac (1278616855765692875420484980098623579147391802214836785602355517613907501408) (6392848481765379512184242338427647043910892537786655524023731367771527020665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6392848481765379512184242338427647043910892537786655524023731367771527020665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6392848481765379512184242338427647043910892537786655524023731367771527020665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1278616855765692875420484980098623579147391802214836785602355517613907501408 : Int) * 6392848481765379512184242338427647043910892537786655524023731367771527020665 = (1278616855765692875420484980098623579147391802214836785602355517613907501408 : Int) * 6392848481765379512184242338427647043910892537786655524023731367771527020665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH3)) = q11EdgeS003G030082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F00LogY ^ 2) 2 3 q11EdgeS003G030082F00LogH3 q11EdgeS003G030082F00LogH2 q11EdgeS003G030082F00LogH3_exact hBridge32
theorem q11EdgeS003G030082F00LogH1_exact : hsum (q11EdgeS003G030082F00LogY ^ 2) 1 5 = q11EdgeS003G030082F00LogH1 := by
  have hBridge1 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt2 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge6 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge8 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F00LogH1 = N3.frac (2613667491062693090980067971158805310425574840792376141575591298882528476317323411784549285580707747) (7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F00LogH2 = N3.frac (1278616855765692875420484980098623579147391802214836785602355517613907501408) (6392848481765379512184242338427647043910892537786655524023731367771527020665) := rfl
  have hInt19 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6392848481765379512184242338427647043910892537786655524023731367771527020665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63331284671516464849 : Int) * (1278616855765692875420484980098623579147391802214836785602355517613907501408 : Int) * (7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 : Int) = (80976448078296403830153156449790116133009773325151754024660095040189696556781164894782650007392 : Int) * 1226489188068262412375761 * 6392848481765379512184242338427647043910892537786655524023731367771527020665 := rfl
  have hBridge23 : ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH2) = N3.frac (80976448078296403830153156449790116133009773325151754024660095040189696556781164894782650007392) (7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 + (80976448078296403830153156449790116133009773325151754024660095040189696556781164894782650007392 : Int) * 3) * (7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 : Int) = (2613667491062693090980067971158805310425574840792376141575591298882528476317323411784549285580707747 : Int) * 3 * 7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH2)) = N3.frac (2613667491062693090980067971158805310425574840792376141575591298882528476317323411784549285580707747) (7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2613667491062693090980067971158805310425574840792376141575591298882528476317323411784549285580707747 : Int) * 7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 = (2613667491062693090980067971158805310425574840792376141575591298882528476317323411784549285580707747 : Int) * 7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH2)) = q11EdgeS003G030082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F00LogY ^ 2) 1 4 q11EdgeS003G030082F00LogH2 q11EdgeS003G030082F00LogH1 q11EdgeS003G030082F00LogH2_exact hBridge32
theorem q11EdgeS003G030082F00LogH0_exact : hsum (q11EdgeS003G030082F00LogY ^ 2) 0 6 = q11EdgeS003G030082F00LogH0 := by
  have hBridge1 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt2 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge6 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge8 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F00LogH0 = N3.frac (9616772333687429437950681263919789910157522547737169685207972146632938051852675388419965460785841071570671454816238335770668) (9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F00LogH1 = N3.frac (2613667491062693090980067971158805310425574840792376141575591298882528476317323411784549285580707747) (7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065) := rfl
  have hInt19 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (63331284671516464849 : Int) * (2613667491062693090980067971158805310425574840792376141575591298882528476317323411784549285580707747 : Int) * (9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 : Int) = (165526919913179631838871489705154080929562873140706819264520404598990095504179369658759673436492949938222544340867485203 : Int) * 1226489188068262412375761 * 7840759543843844383728713454007066560928325493057152969464699916362464859862299891858963508792101065 := rfl
  have hBridge23 : ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH1) = N3.frac (165526919913179631838871489705154080929562873140706819264520404598990095504179369658759673436492949938222544340867485203) (9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 + (165526919913179631838871489705154080929562873140706819264520404598990095504179369658759673436492949938222544340867485203 : Int) * 1) * (9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 : Int) = (9616772333687429437950681263919789910157522547737169685207972146632938051852675388419965460785841071570671454816238335770668 : Int) * 1 * 9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH1)) = N3.frac (9616772333687429437950681263919789910157522547737169685207972146632938051852675388419965460785841071570671454816238335770668) (9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9616772333687429437950681263919789910157522547737169685207972146632938051852675388419965460785841071570671454816238335770668 : Int) * 9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 = (9616772333687429437950681263919789910157522547737169685207972146632938051852675388419965460785841071570671454816238335770668 : Int) * 9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082F00LogY ^ 2) * q11EdgeS003G030082F00LogH1)) = q11EdgeS003G030082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F00LogY ^ 2) 0 5 q11EdgeS003G030082F00LogH1 q11EdgeS003G030082F00LogH0 q11EdgeS003G030082F00LogH1_exact hBridge32
theorem q11EdgeS003G030082F00LogP0_exact : (q11EdgeS003G030082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082F00LogP0 := by
  have hBridge1 : q11EdgeS003G030082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082F00LogP1_exact : (q11EdgeS003G030082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082F00LogP1 := by
  have hBridge1 : q11EdgeS003G030082F00LogP1 = N3.frac (63331284671516464849) (1226489188068262412375761) := rfl
  have hBridge2 : q11EdgeS003G030082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt4 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge8 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge10 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (63331284671516464849 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1 * 1226489188068262412375761 := rfl
  have hBridge15 : (q11EdgeS003G030082F00LogP0 * (q11EdgeS003G030082F00LogY ^ 2)) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63331284671516464849 : Int) * 1226489188068262412375761 = (63331284671516464849 : Int) * 1226489188068262412375761 := rfl
  have hBridge19 : (q11EdgeS003G030082F00LogP0 * (q11EdgeS003G030082F00LogY ^ 2)) = q11EdgeS003G030082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F00LogY ^ 2) 0 q11EdgeS003G030082F00LogP0 q11EdgeS003G030082F00LogP1 q11EdgeS003G030082F00LogP0_exact hBridge19
theorem q11EdgeS003G030082F00LogP2_exact : (q11EdgeS003G030082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082F00LogP2 := by
  have hBridge1 : q11EdgeS003G030082F00LogP2 = N3.frac (4010851618144656342990434795298252592801) (1504275728448345565455996276487494448532260329121) := rfl
  have hBridge2 : q11EdgeS003G030082F00LogP1 = N3.frac (63331284671516464849) (1226489188068262412375761) := rfl
  have hBridge3 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt4 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge8 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge10 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge9.trans hBridge8
  have hInt11 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1504275728448345565455996276487494448532260329121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63331284671516464849 : Int) * (63331284671516464849 : Int) * (1504275728448345565455996276487494448532260329121 : Int) = (4010851618144656342990434795298252592801 : Int) * 1226489188068262412375761 * 1226489188068262412375761 := rfl
  have hBridge15 : (q11EdgeS003G030082F00LogP1 * (q11EdgeS003G030082F00LogY ^ 2)) = N3.frac (4010851618144656342990434795298252592801) (1504275728448345565455996276487494448532260329121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1504275728448345565455996276487494448532260329121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1504275728448345565455996276487494448532260329121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4010851618144656342990434795298252592801 : Int) * 1504275728448345565455996276487494448532260329121 = (4010851618144656342990434795298252592801 : Int) * 1504275728448345565455996276487494448532260329121 := rfl
  have hBridge19 : (q11EdgeS003G030082F00LogP1 * (q11EdgeS003G030082F00LogY ^ 2)) = q11EdgeS003G030082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F00LogY ^ 2) 1 q11EdgeS003G030082F00LogP1 q11EdgeS003G030082F00LogP2 q11EdgeS003G030082F00LogP1_exact hBridge19
theorem q11EdgeS003G030082F00LogP3_exact : (q11EdgeS003G030082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082F00LogP3 := by
  have hBridge1 : q11EdgeS003G030082F00LogP3 = N3.frac (254012385603931683590719527049436694418542034188775826952049) (1844977916815405342621714960585179522052205638610867395100643973382836081) := rfl
  have hBridge2 : q11EdgeS003G030082F00LogP2 = N3.frac (4010851618144656342990434795298252592801) (1504275728448345565455996276487494448532260329121) := rfl
  have hBridge3 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt4 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge8 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge10 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge9.trans hBridge8
  have hInt11 : (1504275728448345565455996276487494448532260329121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1844977916815405342621714960585179522052205638610867395100643973382836081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4010851618144656342990434795298252592801 : Int) * (63331284671516464849 : Int) * (1844977916815405342621714960585179522052205638610867395100643973382836081 : Int) = (254012385603931683590719527049436694418542034188775826952049 : Int) * 1504275728448345565455996276487494448532260329121 * 1226489188068262412375761 := rfl
  have hBridge15 : (q11EdgeS003G030082F00LogP2 * (q11EdgeS003G030082F00LogY ^ 2)) = N3.frac (254012385603931683590719527049436694418542034188775826952049) (1844977916815405342621714960585179522052205638610867395100643973382836081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1844977916815405342621714960585179522052205638610867395100643973382836081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1844977916815405342621714960585179522052205638610867395100643973382836081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (254012385603931683590719527049436694418542034188775826952049 : Int) * 1844977916815405342621714960585179522052205638610867395100643973382836081 = (254012385603931683590719527049436694418542034188775826952049 : Int) * 1844977916815405342621714960585179522052205638610867395100643973382836081 := rfl
  have hBridge19 : (q11EdgeS003G030082F00LogP2 * (q11EdgeS003G030082F00LogY ^ 2)) = q11EdgeS003G030082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F00LogY ^ 2) 2 q11EdgeS003G030082F00LogP2 q11EdgeS003G030082F00LogP3 q11EdgeS003G030082F00LogP2_exact hBridge19
theorem q11EdgeS003G030082F00LogP4_exact : (q11EdgeS003G030082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082F00LogP4 := by
  have hBridge1 : q11EdgeS003G030082F00LogP4 = N3.frac (16086930702773608178695222172058356722752861125906707904191108430702519117025601) (2262845467198800687944794647621087030570945308241602588590100985963193321749581498371995240632641) := rfl
  have hBridge2 : q11EdgeS003G030082F00LogP3 = N3.frac (254012385603931683590719527049436694418542034188775826952049) (1844977916815405342621714960585179522052205638610867395100643973382836081) := rfl
  have hBridge3 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt4 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge8 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge10 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge9.trans hBridge8
  have hInt11 : (1844977916815405342621714960585179522052205638610867395100643973382836081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2262845467198800687944794647621087030570945308241602588590100985963193321749581498371995240632641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (254012385603931683590719527049436694418542034188775826952049 : Int) * (63331284671516464849 : Int) * (2262845467198800687944794647621087030570945308241602588590100985963193321749581498371995240632641 : Int) = (16086930702773608178695222172058356722752861125906707904191108430702519117025601 : Int) * 1844977916815405342621714960585179522052205638610867395100643973382836081 * 1226489188068262412375761 := rfl
  have hBridge15 : (q11EdgeS003G030082F00LogP3 * (q11EdgeS003G030082F00LogY ^ 2)) = N3.frac (16086930702773608178695222172058356722752861125906707904191108430702519117025601) (2262845467198800687944794647621087030570945308241602588590100985963193321749581498371995240632641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2262845467198800687944794647621087030570945308241602588590100985963193321749581498371995240632641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2262845467198800687944794647621087030570945308241602588590100985963193321749581498371995240632641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16086930702773608178695222172058356722752861125906707904191108430702519117025601 : Int) * 2262845467198800687944794647621087030570945308241602588590100985963193321749581498371995240632641 = (16086930702773608178695222172058356722752861125906707904191108430702519117025601 : Int) * 2262845467198800687944794647621087030570945308241602588590100985963193321749581498371995240632641 := rfl
  have hBridge19 : (q11EdgeS003G030082F00LogP3 * (q11EdgeS003G030082F00LogY ^ 2)) = q11EdgeS003G030082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F00LogY ^ 2) 3 q11EdgeS003G030082F00LogP3 q11EdgeS003G030082F00LogP4 q11EdgeS003G030082F00LogP3_exact hBridge19
theorem q11EdgeS003G030082F00LogP5_exact : (q11EdgeS003G030082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082F00LogP5 := by
  have hBridge1 : q11EdgeS003G030082F00LogP5 = N3.frac (1018805987828313803067042388155413724569241641968531982554482259897674481999973303225556511349599249) (2775355499788604980755798670253992714596419331851090614253595274524773177996297607229525743466783428173371784205453814801) := rfl
  have hBridge2 : q11EdgeS003G030082F00LogP4 = N3.frac (16086930702773608178695222172058356722752861125906707904191108430702519117025601) (2262845467198800687944794647621087030570945308241602588590100985963193321749581498371995240632641) := rfl
  have hBridge3 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt4 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge8 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge10 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge9.trans hBridge8
  have hInt11 : (2262845467198800687944794647621087030570945308241602588590100985963193321749581498371995240632641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2775355499788604980755798670253992714596419331851090614253595274524773177996297607229525743466783428173371784205453814801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16086930702773608178695222172058356722752861125906707904191108430702519117025601 : Int) * (63331284671516464849 : Int) * (2775355499788604980755798670253992714596419331851090614253595274524773177996297607229525743466783428173371784205453814801 : Int) = (1018805987828313803067042388155413724569241641968531982554482259897674481999973303225556511349599249 : Int) * 2262845467198800687944794647621087030570945308241602588590100985963193321749581498371995240632641 * 1226489188068262412375761 := rfl
  have hBridge15 : (q11EdgeS003G030082F00LogP4 * (q11EdgeS003G030082F00LogY ^ 2)) = N3.frac (1018805987828313803067042388155413724569241641968531982554482259897674481999973303225556511349599249) (2775355499788604980755798670253992714596419331851090614253595274524773177996297607229525743466783428173371784205453814801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2775355499788604980755798670253992714596419331851090614253595274524773177996297607229525743466783428173371784205453814801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2775355499788604980755798670253992714596419331851090614253595274524773177996297607229525743466783428173371784205453814801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1018805987828313803067042388155413724569241641968531982554482259897674481999973303225556511349599249 : Int) * 2775355499788604980755798670253992714596419331851090614253595274524773177996297607229525743466783428173371784205453814801 = (1018805987828313803067042388155413724569241641968531982554482259897674481999973303225556511349599249 : Int) * 2775355499788604980755798670253992714596419331851090614253595274524773177996297607229525743466783428173371784205453814801 := rfl
  have hBridge19 : (q11EdgeS003G030082F00LogP4 * (q11EdgeS003G030082F00LogY ^ 2)) = q11EdgeS003G030082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F00LogY ^ 2) 4 q11EdgeS003G030082F00LogP4 q11EdgeS003G030082F00LogP5 q11EdgeS003G030082F00LogP4_exact hBridge19
theorem q11EdgeS003G030082F00LogP6_exact : (q11EdgeS003G030082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082F00LogP6 := by
  have hBridge1 : q11EdgeS003G030082F00LogP6 = N3.frac (64522292040200480016621540308519820964350314415888740785789711701720701265064005887775191372733530696761949641345298401) (3403943513536512756115841161428969674674987953491636410975362289047735794378266904130919854606054361847524784411823394403243007545743090915438561) := rfl
  have hBridge2 : q11EdgeS003G030082F00LogP5 = N3.frac (1018805987828313803067042388155413724569241641968531982554482259897674481999973303225556511349599249) (2775355499788604980755798670253992714596419331851090614253595274524773177996297607229525743466783428173371784205453814801) := rfl
  have hBridge3 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hInt4 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge8 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge10 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge9.trans hBridge8
  have hInt11 : (2775355499788604980755798670253992714596419331851090614253595274524773177996297607229525743466783428173371784205453814801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3403943513536512756115841161428969674674987953491636410975362289047735794378266904130919854606054361847524784411823394403243007545743090915438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1018805987828313803067042388155413724569241641968531982554482259897674481999973303225556511349599249 : Int) * (63331284671516464849 : Int) * (3403943513536512756115841161428969674674987953491636410975362289047735794378266904130919854606054361847524784411823394403243007545743090915438561 : Int) = (64522292040200480016621540308519820964350314415888740785789711701720701265064005887775191372733530696761949641345298401 : Int) * 2775355499788604980755798670253992714596419331851090614253595274524773177996297607229525743466783428173371784205453814801 * 1226489188068262412375761 := rfl
  have hBridge15 : (q11EdgeS003G030082F00LogP5 * (q11EdgeS003G030082F00LogY ^ 2)) = N3.frac (64522292040200480016621540308519820964350314415888740785789711701720701265064005887775191372733530696761949641345298401) (3403943513536512756115841161428969674674987953491636410975362289047735794378266904130919854606054361847524784411823394403243007545743090915438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3403943513536512756115841161428969674674987953491636410975362289047735794378266904130919854606054361847524784411823394403243007545743090915438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3403943513536512756115841161428969674674987953491636410975362289047735794378266904130919854606054361847524784411823394403243007545743090915438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64522292040200480016621540308519820964350314415888740785789711701720701265064005887775191372733530696761949641345298401 : Int) * 3403943513536512756115841161428969674674987953491636410975362289047735794378266904130919854606054361847524784411823394403243007545743090915438561 = (64522292040200480016621540308519820964350314415888740785789711701720701265064005887775191372733530696761949641345298401 : Int) * 3403943513536512756115841161428969674674987953491636410975362289047735794378266904130919854606054361847524784411823394403243007545743090915438561 := rfl
  have hBridge19 : (q11EdgeS003G030082F00LogP5 * (q11EdgeS003G030082F00LogY ^ 2)) = q11EdgeS003G030082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F00LogY ^ 2) 5 q11EdgeS003G030082F00LogP5 q11EdgeS003G030082F00LogP6 q11EdgeS003G030082F00LogP5_exact hBridge19
def q11EdgeS003G030082F00LogPositive : QI := ⟨((1151086123149 : Rat) / 549755813888), ((575543061575 : Rat) / 274877906944)⟩
theorem q11EdgeS003G030082F00LogPositive_exact : logPos q11EdgeS003G030082F00LogArgument q11EdgeS003G030082F00LogK = q11EdgeS003G030082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082F00LogArgument q11EdgeS003G030082F00LogK q11EdgeS003G030082F00LogDown q11EdgeS003G030082F00LogUp q11EdgeS003G030082F00LogY q11EdgeS003G030082F00LogH0 q11EdgeS003G030082F00LogP6 q11EdgeS003G030082F00LogPositive
    q11EdgeS003G030082F00LogDown_exact q11EdgeS003G030082F00LogUp_exact q11EdgeS003G030082F00LogY_exact q11EdgeS003G030082F00LogH0_exact q11EdgeS003G030082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F00LogDown = N3.frac (557713909431) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G030082F00LogUp = N3.frac (1115427818863) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082F00LogY = N3.frac (7958095543) (1107469723319) := rfl
  have hBridge7 : q11EdgeS003G030082F00LogH0 = N3.frac (9616772333687429437950681263919789910157522547737169685207972146632938051852675388419965460785841071570671454816238335770668) (9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465) := rfl
  have hBridge8 : q11EdgeS003G030082F00LogP6 = N3.frac (64522292040200480016621540308519820964350314415888740785789711701720701265064005887775191372733530696761949641345298401) (3403943513536512756115841161428969674674987953491636410975362289047735794378266904130919854606054361847524784411823394403243007545743090915438561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (557713909431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557713909430 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1107469723319 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1107469723318 rfl
  have hInt15 : (0 : Int) * 1107469723319 ≤ (7958095543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7958095543 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G030082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7958095543 : Int) * (9616772333687429437950681263919789910157522547737169685207972146632938051852675388419965460785841071570671454816238335770668 : Int) * (10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335 : Int) = (76531193046763640965282311620213686793520950615069174807288276168187726767443878901210720945693743109172904514090432183922290480932724 : Int) * 1107469723319 * 9616606806767516258318842392430084756076592984864028978388707626228339061757171209050306701112404578620733232271897468285465 := rfl
  have hBridge21 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogH0) = N3.frac (76531193046763640965282311620213686793520950615069174807288276168187726767443878901210720945693743109172904514090432183922290480932724) (10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (76531193046763640965282311620213686793520950615069174807288276168187726767443878901210720945693743109172904514090432183922290480932724 : Int) * (10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335 : Int) = (153062386093527281930564623240427373587041901230138349614576552336375453534887757802421441891387486218345809028180864367844580961865448 : Int) * 1 * 10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogH0)) = N3.frac (153062386093527281930564623240427373587041901230138349614576552336375453534887757802421441891387486218345809028180864367844580961865448) (10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3403943513536512756115841161428969674674987953491636410975362289047735794378266904130919854606054361847524784411823394403243007545743090915438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3769764381129786513219724736160692660283550350103040616043430649177482464183511923944604509533530731857551382657557178752050946683005530132376605576213503959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7958095543 : Int) * (64522292040200480016621540308519820964350314415888740785789711701720701265064005887775191372733530696761949641345298401 : Int) * (3769764381129786513219724736160692660283550350103040616043430649177482464183511923944604509533530731857551382657557178752050946683005530132376605576213503959 : Int) = (513474564709263816846736445847026432143554199043732836431275422428718458168340326865229508649322762364554955972780467729003126743 : Int) * 1107469723319 * 3403943513536512756115841161428969674674987953491636410975362289047735794378266904130919854606054361847524784411823394403243007545743090915438561 := rfl
  have hBridge31 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogP6) = N3.frac (513474564709263816846736445847026432143554199043732836431275422428718458168340326865229508649322762364554955972780467729003126743) (3769764381129786513219724736160692660283550350103040616043430649177482464183511923944604509533530731857551382657557178752050946683005530132376605576213503959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1107469723319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (7958095543 : Int) * (7958095543 : Int) * (1226489188068262412375761 : Int) = (63331284671516464849 : Int) * 1107469723319 * 1107469723319 := rfl
  have hBridge36 : (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) = N3.frac (63331284671516464849) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G030082F00LogY ^ 2) = (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogY) := pow_two q11EdgeS003G030082F00LogY
  have hBridge38 : (q11EdgeS003G030082F00LogY ^ 2) = N3.frac (63331284671516464849) (1226489188068262412375761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1226489188068262412375761 - (63331284671516464849 : Int) * 1) * (1226489188068262412375761 : Int) = (1226425856783590895910912 : Int) * 1 * 1226489188068262412375761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G030082F00LogY ^ 2)) = N3.frac (1226425856783590895910912) (1226489188068262412375761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3769764381129786513219724736160692660283550350103040616043430649177482464183511923944604509533530731857551382657557178752050946683005530132376605576213503959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1226489188068262412375761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3769569724688059620570784987635981189226962328100851981842691951434428089907408346635426073911229981456959828360365719872651984623551191534513135606801891328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1226425856783590895910912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (513474564709263816846736445847026432143554199043732836431275422428718458168340326865229508649322762364554955972780467729003126743 : Int) * 1226489188068262412375761 * (3769569724688059620570784987635981189226962328100851981842691951434428089907408346635426073911229981456959828360365719872651984623551191534513135606801891328 : Int) = (513474564709263816846736445847026432143554199043732836431275422428718458168340326865229508649322762364554955972780467729003126743 : Int) * 3769764381129786513219724736160692660283550350103040616043430649177482464183511923944604509533530731857551382657557178752050946683005530132376605576213503959 * (1226425856783590895910912 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogP6) / ((1 : Rat) - (q11EdgeS003G030082F00LogY ^ 2))) = N3.frac (513474564709263816846736445847026432143554199043732836431275422428718458168340326865229508649322762364554955972780467729003126743) (3769569724688059620570784987635981189226962328100851981842691951434428089907408346635426073911229981456959828360365719872651984623551191534513135606801891328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3769569724688059620570784987635981189226962328100851981842691951434428089907408346635426073911229981456959828360365719872651984623551191534513135606801891328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1884784862344029810285392493817990594613481164050425990921345975717214044953704173317713036955614990728479914180182859936325992311775595767256567803400945664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (513474564709263816846736445847026432143554199043732836431275422428718458168340326865229508649322762364554955972780467729003126743 : Int) * (1884784862344029810285392493817990594613481164050425990921345975717214044953704173317713036955614990728479914180182859936325992311775595767256567803400945664 : Int) = (513474564709263816846736445847026432143554199043732836431275422428718458168340326865229508649322762364554955972780467729003126743 : Int) * 1 * 3769569724688059620570784987635981189226962328100851981842691951434428089907408346635426073911229981456959828360365719872651984623551191534513135606801891328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogP6) / ((1 : Rat) - (q11EdgeS003G030082F00LogY ^ 2)))) = N3.frac (513474564709263816846736445847026432143554199043732836431275422428718458168340326865229508649322762364554955972780467729003126743) (1884784862344029810285392493817990594613481164050425990921345975717214044953704173317713036955614990728479914180182859936325992311775595767256567803400945664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G030082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G030082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G030082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G030082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1115427818863 : Int) * 549755813888 - (557713909431 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G030082F00LogUp - q11EdgeS003G030082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1115427818862 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (557713909431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1115427818862 : Int) = (1 : Int) * 1099511627776 * (557713909431 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G030082F00LogUp - q11EdgeS003G030082F00LogDown) / q11EdgeS003G030082F00LogDown) = N3.frac (1) (1115427818862) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1884784862344029810285392493817990594613481164050425990921345975717214044953704173317713036955614990728479914180182859936325992311775595767256567803400945664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11518129714324626618410731906665498078193496002530381055630447629382974719161525503608246336950980498896266142212228588499769953016406418577679025465228001280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((153062386093527281930564623240427373587041901230138349614576552336375453534887757802421441891387486218345809028180864367844580961865448 : Int) * 1884784862344029810285392493817990594613481164050425990921345975717214044953704173317713036955614990728479914180182859936325992311775595767256567803400945664 - (513474564709263816846736445847026432143554199043732836431275422428718458168340326865229508649322762364554955972780467729003126743 : Int) * 10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335) * (11518129714324626618410731906665498078193496002530381055630447629382974719161525503608246336950980498896266142212228588499769953016406418577679025465228001280 : Int) = (165537626107667535317755738852465155591146535637486783263612315876097174762991469921766108734298562399124012486031803816017713597974005704325394037953325079 : Int) * 10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335 * 1884784862344029810285392493817990594613481164050425990921345975717214044953704173317713036955614990728479914180182859936325992311775595767256567803400945664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogP6) / ((1 : Rat) - (q11EdgeS003G030082F00LogY ^ 2))))) = N3.frac (165537626107667535317755738852465155591146535637486783263612315876097174762991469921766108734298562399124012486031803816017713597974005704325394037953325079) (11518129714324626618410731906665498078193496002530381055630447629382974719161525503608246336950980498896266142212228588499769953016406418577679025465228001280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G030082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11518129714324626618410731906665498078193496002530381055630447629382974719161525503608246336950980498896266142212228588499769953016406418577679025465228001280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1098454448158705388871262732187795455760335541012800317347569239557549926677849340782951959319208192720057119580481394624688144017830507142799284502528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((165537626107667535317755738852465155591146535637486783263612315876097174762991469921766108734298562399124012486031803816017713597974005704325394037953325079 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 11518129714324626618410731906665498078193496002530381055630447629382974719161525503608246336950980498896266142212228588499769953016406418577679025465228001280) * (1098454448158705388871262732187795455760335541012800317347569239557549926677849340782951959319208192720057119580481394624688144017830507142799284502528000000000000000000000 : Int) = (2299958709385986069775456910558994268702565225549748821351251269399957431610154469645742479238698300440241320318765234249022237772946202902093182560041060772258712563852903 : Int) * 11518129714324626618410731906665498078193496002530381055630447629382974719161525503608246336950980498896266142212228588499769953016406418577679025465228001280 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogP6) / ((1 : Rat) - (q11EdgeS003G030082F00LogY ^ 2))))) + ((q11EdgeS003G030082F00LogK : Rat) * L2.lo)) = N3.frac (2299958709385986069775456910558994268702565225549748821351251269399957431610154469645742479238698300440241320318765234249022237772946202902093182560041060772258712563852903) (1098454448158705388871262732187795455760335541012800317347569239557549926677849340782951959319208192720057119580481394624688144017830507142799284502528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1884784862344029810285392493817990594613481164050425990921345975717214044953704173317713036955614990728479914180182859936325992311775595767256567803400945664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (103663167428921639565696587159989482703741464022773429500674028664446772472453729532474217032558824490066395279910057296497929577147657767199111229187052011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((153062386093527281930564623240427373587041901230138349614576552336375453534887757802421441891387486218345809028180864367844580961865448 : Int) * 1884784862344029810285392493817990594613481164050425990921345975717214044953704173317713036955614990728479914180182859936325992311775595767256567803400945664 + (513474564709263816846736445847026432143554199043732836431275422428718458168340326865229508649322762364554955972780467729003126743 : Int) * 10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335) * (103663167428921639565696587159989482703741464022773429500674028664446772472453729532474217032558824490066395279910057296497929577147657767199111229187052011520 : Int) = (1489838634969007817859801706154388518339338673878390092545418378675836467677535236736191445767717460109552067549532185769663282482811208344779996531923867441 : Int) * 10650100879558433327357202516428913984863864036919542527531740265253083928241134452851055871033046328203892215381066850981240500859258335 * 1884784862344029810285392493817990594613481164050425990921345975717214044953704173317713036955614990728479914180182859936325992311775595767256567803400945664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogP6) / ((1 : Rat) - (q11EdgeS003G030082F00LogY ^ 2))))) = N3.frac (1489838634969007817859801706154388518339338673878390092545418378675836467677535236736191445767717460109552067549532185769663282482811208344779996531923867441) (103663167428921639565696587159989482703741464022773429500674028664446772472453729532474217032558824490066395279910057296497929577147657767199111229187052011520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (103663167428921639565696587159989482703741464022773429500674028664446772472453729532474217032558824490066395279910057296497929577147657767199111229187052011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1115427818862 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4936341306139125693604599388570927747797212572513020452413048984021274879640653787260677001550420213812685489519526537928472837007031322247576725199383429120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1489838634969007817859801706154388518339338673878390092545418378675836467677535236736191445767717460109552067549532185769663282482811208344779996531923867441 : Int) * 1115427818862 + (1 : Int) * 103663167428921639565696587159989482703741464022773429500674028664446772472453729532474217032558824490066395279910057296497929577147657767199111229187052011520) * (4936341306139125693604599388570927747797212572513020452413048984021274879640653787260677001550420213812685489519526537928472837007031322247576725199383429120 : Int) = (70944696907711600455176461574952320076263458619337380738366314617667073303826114947582946442036107157461612549604133361727159935860948759403545057300964781 : Int) * 103663167428921639565696587159989482703741464022773429500674028664446772472453729532474217032558824490066395279910057296497929577147657767199111229187052011520 * 1115427818862 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogP6) / ((1 : Rat) - (q11EdgeS003G030082F00LogY ^ 2))))) + ((q11EdgeS003G030082F00LogUp - q11EdgeS003G030082F00LogDown) / q11EdgeS003G030082F00LogDown)) = N3.frac (70944696907711600455176461574952320076263458619337380738366314617667073303826114947582946442036107157461612549604133361727159935860948759403545057300964781) (4936341306139125693604599388570927747797212572513020452413048984021274879640653787260677001550420213812685489519526537928472837007031322247576725199383429120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G030082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4936341306139125693604599388570927747797212572513020452413048984021274879640653787260677001550420213812685489519526537928472837007031322247576725199383429120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (470766192068016595230541170937626623897286660434057278863243959810378540004792574621265125422517796880024479820206311982009204579070217346913979072512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((70944696907711600455176461574952320076263458619337380738366314617667073303826114947582946442036107157461612549604133361727159935860948759403545057300964781 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4936341306139125693604599388570927747797212572513020452413048984021274879640653787260677001550420213812685489519526537928472837007031322247576725199383429120) * (470766192068016595230541170937626623897286660434057278863243959810378540004792574621265125422517796880024479820206311982009204579070217346913979072512000000000000000000000 : Int) = (985696589737273222655742050515385105164363482461173103891069660875974986656460931211605767504415921686855424448541635439888894679030824540373998270671338983360803669382173 : Int) * 4936341306139125693604599388570927747797212572513020452413048984021274879640653787260677001550420213812685489519526537928472837007031322247576725199383429120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogP6) / ((1 : Rat) - (q11EdgeS003G030082F00LogY ^ 2))))) + ((q11EdgeS003G030082F00LogUp - q11EdgeS003G030082F00LogDown) / q11EdgeS003G030082F00LogDown)) + ((q11EdgeS003G030082F00LogK : Rat) * L2.hi)) = N3.frac (985696589737273222655742050515385105164363482461173103891069660875974986656460931211605767504415921686855424448541635439888894679030824540373998270671338983360803669382173) (470766192068016595230541170937626623897286660434057278863243959810378540004792574621265125422517796880024479820206311982009204579070217346913979072512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1098454448158705388871262732187795455760335541012800317347569239557549926677849340782951959319208192720057119580481394624688144017830507142799284502528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2302172246298 : Int) * 1098454448158705388871262732187795455760335541012800317347569239557549926677849340782951959319208192720057119580481394624688144017830507142799284502528000000000000000000000 ≤ (2299958709385986069775456910558994268702565225549748821351251269399957431610154469645742479238698300440241320318765234249022237772946202902093182560041060772258712563852903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016897960320807642357978090283866747373298472470973630041100069559524101085281166529213715355641854476534248226298428896803054588087655291016363462572675280007715753033728 rfl
  have hInt114 : (2299958709385986069775456910558994268702565225549748821351251269399957431610154469645742479238698300440241320318765234249022237772946202902093182560041060772258712563852903 : Int) * 1099511627776 < ((2302172246298 : Int)+1) * 1098454448158705388871262732187795455760335541012800317347569239557549926677849340782951959319208192720057119580481394624688144017830507142799284502528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81556487837897746513284641903928708387037068541826687306469169998025825592568174253738243963566338243522871354182965727885089429742851851782921039955324719992284246966271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogP6) / ((1 : Rat) - (q11EdgeS003G030082F00LogY ^ 2))))) + ((q11EdgeS003G030082F00LogK : Rat) * L2.lo))) = N3.frac (2302172246298) 1099511627776 := root129_rdn_cert (2302172246298 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (470766192068016595230541170937626623897286660434057278863243959810378540004792574621265125422517796880024479820206311982009204579070217346913979072512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2302172246300 : Int)-1) * 470766192068016595230541170937626623897286660434057278863243959810378540004792574621265125422517796880024479820206311982009204579070217346913979072512000000000000000000000 < (985696589737273222655742050515385105164363482461173103891069660875974986656460931211605767504415921686855424448541635439888894679030824540373998270671338983360803669382173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429095986367406368465475953410171725214774134754562036848718093367882442427908364382387402455176968398039826580879008034287914070950513522025321271434221637946767466037247 rfl
  have hInt118 : (985696589737273222655742050515385105164363482461173103891069660875974986656460931211605767504415921686855424448541635439888894679030824540373998270671338983360803669382173 : Int) * 1099511627776 ≤ (2302172246300 : Int) * 470766192068016595230541170937626623897286660434057278863243959810378540004792574621265125422517796880024479820206311982009204579070217346913979072512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41670205700610226765065217527454898682512525679495242014525866442496097576884210238877722967340828481984653239327303947721290508119703824888657801077778362053232533962752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogP6) / ((1 : Rat) - (q11EdgeS003G030082F00LogY ^ 2))))) + ((q11EdgeS003G030082F00LogUp - q11EdgeS003G030082F00LogDown) / q11EdgeS003G030082F00LogDown)) + ((q11EdgeS003G030082F00LogK : Rat) * L2.hi))) = N3.frac (2302172246300) 1099511627776 := root129_rup_cert (2302172246300 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G030082F00LogPositive.lo = N3.frac (1151086123149) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G030082F00LogPositive.hi = N3.frac (575543061575) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2302172246298 : Int) * 549755813888 = (1151086123149 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogP6) / ((1 : Rat) - (q11EdgeS003G030082F00LogY ^ 2))))) + ((q11EdgeS003G030082F00LogK : Rat) * L2.lo))) = q11EdgeS003G030082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2302172246300 : Int) * 274877906944 = (575543061575 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082F00LogY * q11EdgeS003G030082F00LogP6) / ((1 : Rat) - (q11EdgeS003G030082F00LogY ^ 2))))) + ((q11EdgeS003G030082F00LogUp - q11EdgeS003G030082F00LogDown) / q11EdgeS003G030082F00LogDown)) + ((q11EdgeS003G030082F00LogK : Rat) * L2.hi))) = q11EdgeS003G030082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G030082F00LogValue : QI := ⟨((1151086123149 : Rat) / 549755813888), ((575543061575 : Rat) / 274877906944)⟩
theorem q11EdgeS003G030082F00LogValue_exact : logI q11EdgeS003G030082F00LogArgument = q11EdgeS003G030082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082F00LogArgument q11EdgeS003G030082F00LogK q11EdgeS003G030082F00LogPositive q11EdgeS003G030082F00LogValue q11EdgeS003G030082F00LogK_exact q11EdgeS003G030082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F00LogArgument = N3.frac (811020881321635101536418891070400361) (99931039272867182911115034025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt7 : (0 : Int) * 99931039272867182911115034025000000 < (811020881321635101536418891070400361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811020881321635101536418891070400360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082F00LogPositive.lo = N3.frac (1151086123149) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G030082F00LogPositive.hi = N3.frac (575543061575) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G030082F00LogValue.lo = N3.frac (1151086123149) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G030082F00LogValue.hi = N3.frac (575543061575) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1151086123149 : Int) * 549755813888 = (1151086123149 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G030082F00LogPositive.lo = q11EdgeS003G030082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (575543061575 : Int) * 274877906944 = (575543061575 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G030082F00LogPositive.hi = q11EdgeS003G030082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082F00AtanMagnitude : Rat := ((42418606064604761 : Rat) / 6301704296875000)
def q11EdgeS003G030082F00AtanReduced : Rat := ((6301704296875000 : Rat) / 42418606064604761)
def q11EdgeS003G030082F00AtanRatio : Rat := ((-17211788877104761 : Rat) / 175976128555294044)
def q11EdgeS003G030082F00AtanDown : Rat := ((-107540506549 : Rat) / 1099511627776)
def q11EdgeS003G030082F00AtanUp : Rat := ((-26885126637 : Rat) / 274877906944)
def q11EdgeS003G030082F00AtanIndex : Nat := 1
theorem q11EdgeS003G030082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082F00AtanArgument = q11EdgeS003G030082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082F00AtanArgument = N3.frac (42418606064604761) (6301704296875000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6301704296875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6301704296874999 rfl
  have hInt5 : (0 : Int) * 6301704296875000 ≤ (42418606064604761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42418606064604761 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082F00AtanMagnitude = N3.frac (42418606064604761) (6301704296875000) := rfl
  have hInt8 : (6301704296875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6301704296875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42418606064604761 : Int) * 6301704296875000 = (42418606064604761 : Int) * 6301704296875000 := rfl
  have hBridge11 : q11EdgeS003G030082F00AtanArgument = q11EdgeS003G030082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082F00AtanMagnitude = q11EdgeS003G030082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G030082F00AtanMagnitude = N3.frac (42418606064604761) (6301704296875000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6301704296875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6301704296874999 rfl
  have hInt5 : (1 : Int) * 6301704296875000 < (42418606064604761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36116901767729760 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6301704296875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42418606064604761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42418606064604761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6301704296875000 * (42418606064604761 : Int) = (6301704296875000 : Int) * 1 * (42418606064604761 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082F00AtanMagnitude) = N3.frac (6301704296875000) (42418606064604761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082F00AtanReduced = N3.frac (6301704296875000) (42418606064604761) := rfl
  have hInt14 : (42418606064604761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (42418606064604761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6301704296875000 : Int) * 42418606064604761 = (6301704296875000 : Int) * 42418606064604761 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082F00AtanMagnitude) = q11EdgeS003G030082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082F00AtanIndex_exact : atIdx q11EdgeS003G030082F00AtanReduced = q11EdgeS003G030082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G030082F00AtanReduced = N3.frac (6301704296875000) (42418606064604761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (42418606064604761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42418606064604760 rfl
  have hInt12 : (1 : Int) * 42418606064604761 ≤ (6301704296875000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7995028310395239 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (42418606064604761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42418606064604760 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (6301704296875000 : Int) * 8 < (3 : Int) * 42418606064604761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76842183818814282 rfl
  have hBridge25 : q11EdgeS003G030082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G030082F00AtanIndex]
theorem q11EdgeS003G030082F00AtanRatio_exact : (q11EdgeS003G030082F00AtanReduced - (q11EdgeS003G030082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082F00AtanReduced * ((q11EdgeS003G030082F00AtanIndex : Rat) / 4)) = q11EdgeS003G030082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G030082F00AtanReduced = N3.frac (6301704296875000) (42418606064604761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G030082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G030082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (42418606064604761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169674424258419044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6301704296875000 : Int) * 4 - (1 : Int) * 42418606064604761) * (169674424258419044 : Int) = (-17211788877104761 : Int) * 42418606064604761 * 4 := rfl
  have hBridge16 : (q11EdgeS003G030082F00AtanReduced - ((q11EdgeS003G030082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-17211788877104761) (169674424258419044) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (42418606064604761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42418606064604761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6301704296875000 : Int) * (1 : Int) * (42418606064604761 : Int) = (1575426074218750 : Int) * 42418606064604761 * 4 := rfl
  have hBridge22 : (q11EdgeS003G030082F00AtanReduced * ((q11EdgeS003G030082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1575426074218750) (42418606064604761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42418606064604761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42418606064604761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 42418606064604761 + (1575426074218750 : Int) * 1) * (42418606064604761 : Int) = (43994032138823511 : Int) * 1 * 42418606064604761 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082F00AtanReduced * ((q11EdgeS003G030082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (43994032138823511) (42418606064604761) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (169674424258419044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (42418606064604761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175976128555294044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43994032138823511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-17211788877104761 : Int) * 42418606064604761 * (175976128555294044 : Int) = (-17211788877104761 : Int) * 169674424258419044 * (43994032138823511 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082F00AtanReduced - ((q11EdgeS003G030082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082F00AtanReduced * ((q11EdgeS003G030082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-17211788877104761) (175976128555294044) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082F00AtanRatio = N3.frac (-17211788877104761) (175976128555294044) := rfl
  have hInt35 : (175976128555294044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (175976128555294044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-17211788877104761 : Int) * 175976128555294044 = (-17211788877104761 : Int) * 175976128555294044 := rfl
  have hBridge38 : ((q11EdgeS003G030082F00AtanReduced - ((q11EdgeS003G030082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082F00AtanReduced * ((q11EdgeS003G030082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082F00AtanDown_exact : rdn q11EdgeS003G030082F00AtanRatio = q11EdgeS003G030082F00AtanDown := by
  have hBridge1 : q11EdgeS003G030082F00AtanRatio = N3.frac (-17211788877104761) (175976128555294044) := rfl
  have hInt2 : 0 < (175976128555294044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-107540506549 : Int) * 175976128555294044 ≤ (-17211788877104761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165958062213252620 rfl
  have hInt4 : (-17211788877104761 : Int) * 1099511627776 < ((-107540506549 : Int)+1) * 175976128555294044 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10018066342041423 rfl
  have hBridge5 : (rdn q11EdgeS003G030082F00AtanRatio) = N3.frac (-107540506549) 1099511627776 := root129_rdn_cert (-107540506549 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107540506549 : Int) * 1099511627776 = (-107540506549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082F00AtanRatio) = q11EdgeS003G030082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082F00AtanUp_exact : rup q11EdgeS003G030082F00AtanRatio = q11EdgeS003G030082F00AtanUp := by
  have hBridge1 : q11EdgeS003G030082F00AtanRatio = N3.frac (-17211788877104761) (175976128555294044) := rfl
  have hInt2 : 0 < (175976128555294044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-107540506548 : Int)-1) * 175976128555294044 < (-17211788877104761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165958062213252619 rfl
  have hInt4 : (-17211788877104761 : Int) * 1099511627776 ≤ (-107540506548 : Int) * 175976128555294044 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10018066342041424 rfl
  have hBridge5 : (rup q11EdgeS003G030082F00AtanRatio) = N3.frac (-107540506548) 1099511627776 := root129_rup_cert (-107540506548 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082F00AtanUp = N3.frac (-26885126637) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107540506548 : Int) * 274877906944 = (-26885126637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082F00AtanRatio) = q11EdgeS003G030082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082F00AtanH0 : Rat := ((1274160995984455738413391012652814121117795733986954365490759453426765514912350228823155155597352680886863983000623500223579 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G030082F00AtanH1 : Rat := ((350428663501069361781704641390204723731148906463791327526642469074682032012173610608994929127792141 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G030082F00AtanH2 : Rat := ((173731455234975674572174066960141522188824368113859923657035926357889012299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G030082F00AtanH3 : Rat := ((143620537424854466816051412740172772184458918174735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G030082F00AtanH4 : Rat := ((13194099370821581314763327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G030082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082F00AtanP1 : Rat := ((11564960548815511889401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G030082F00AtanP2 : Rat := ((133748312495659185959360068345250388856138801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G030082F00AtanP3 : Rat := ((1546793957482947245901325122092083730440011717377522656781016748201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G030082F00AtanP4 : Rat := ((17888611095436503144395048108659230569178304401045001880375725694911987187183222577717601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G030082F00AtanP5 : Rat := ((206881081591826596737205793711316101914823655845949712377284806200819821997289638722230212745727750353723047001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G030082F00AtanP6 : Rat := ((2392571546905757612253163476612319618504962074462450102783906704006339054314157928423947715753394840606354713166636644682464236736401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G030082F00AtanH6_exact : hsum (-q11EdgeS003G030082F00AtanDown ^ 2) 6 0 = q11EdgeS003G030082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge8 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (-11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082F00AtanH5_exact : hsum (-q11EdgeS003G030082F00AtanDown ^ 2) 5 1 = q11EdgeS003G030082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge8 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (-11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11564960548815511889401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH6)) = q11EdgeS003G030082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F00AtanDown ^ 2) 5 0 q11EdgeS003G030082F00AtanH6 q11EdgeS003G030082F00AtanH5 q11EdgeS003G030082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e7b72f738ff0481 : q11EdgeS003G030082F00AtanH4 = N3.frac (13194099370821581314763327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanH4_exact : hsum (-q11EdgeS003G030082F00AtanDown ^ 2) 4 2 = q11EdgeS003G030082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge8 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (-11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F00AtanH4 = N3.frac (13194099370821581314763327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e7b72f738ff0481
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11564960548815511889401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11564960548815511889401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH5) = N3.frac (-11564960548815511889401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11564960548815511889401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13194099370821581314763327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH5)) = N3.frac (13194099370821581314763327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13194099370821581314763327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13194099370821581314763327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH5)) = q11EdgeS003G030082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F00AtanDown ^ 2) 4 1 q11EdgeS003G030082F00AtanH5 q11EdgeS003G030082F00AtanH4 q11EdgeS003G030082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa55272d163a64f4 : q11EdgeS003G030082F00AtanH3 = N3.frac (143620537424854466816051412740172772184458918174735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanH3_exact : hsum (-q11EdgeS003G030082F00AtanDown ^ 2) 3 3 = q11EdgeS003G030082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge8 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (-11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F00AtanH3 = N3.frac (143620537424854466816051412740172772184458918174735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa55272d163a64f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F00AtanH4 = N3.frac (13194099370821581314763327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e7b72f738ff0481
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11564960548815511889401 : Int) * (13194099370821581314763327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-152589238700703155159055099819892394496914797127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH4) = N3.frac (-152589238700703155159055099819892394496914797127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-152589238700703155159055099819892394496914797127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143620537424854466816051412740172772184458918174735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH4)) = N3.frac (143620537424854466816051412740172772184458918174735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143620537424854466816051412740172772184458918174735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143620537424854466816051412740172772184458918174735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH4)) = q11EdgeS003G030082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F00AtanDown ^ 2) 3 2 q11EdgeS003G030082F00AtanH4 q11EdgeS003G030082F00AtanH3 q11EdgeS003G030082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8a0198688e65613d : q11EdgeS003G030082F00AtanH2 = N3.frac (173731455234975674572174066960141522188824368113859923657035926357889012299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanH2_exact : hsum (-q11EdgeS003G030082F00AtanDown ^ 2) 2 4 = q11EdgeS003G030082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge8 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (-11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F00AtanH2 = N3.frac (173731455234975674572174066960141522188824368113859923657035926357889012299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a0198688e65613d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F00AtanH3 = N3.frac (143620537424854466816051412740172772184458918174735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa55272d163a64f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11564960548815511889401 : Int) * (143620537424854466816051412740172772184458918174735 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-237280835616874811314477122681482175619307535365270639400617514016069105 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH3) = N3.frac (-237280835616874811314477122681482175619307535365270639400617514016069105) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-237280835616874811314477122681482175619307535365270639400617514016069105 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173731455234975674572174066960141522188824368113859923657035926357889012299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH3)) = N3.frac (173731455234975674572174066960141522188824368113859923657035926357889012299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173731455234975674572174066960141522188824368113859923657035926357889012299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173731455234975674572174066960141522188824368113859923657035926357889012299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH3)) = q11EdgeS003G030082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F00AtanDown ^ 2) 2 3 q11EdgeS003G030082F00AtanH3 q11EdgeS003G030082F00AtanH2 q11EdgeS003G030082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a5f2e82cfd6e4c5 : q11EdgeS003G030082F00AtanH1 = N3.frac (350428663501069361781704641390204723731148906463791327526642469074682032012173610608994929127792141) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanH1_exact : hsum (-q11EdgeS003G030082F00AtanDown ^ 2) 1 5 = q11EdgeS003G030082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge8 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (-11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F00AtanH1 = N3.frac (350428663501069361781704641390204723731148906463791327526642469074682032012173610608994929127792141) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a5f2e82cfd6e4c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F00AtanH2 = N3.frac (173731455234975674572174066960141522188824368113859923657035926357889012299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a0198688e65613d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-11564960548815511889401 : Int) * (173731455234975674572174066960141522188824368113859923657035926357889012299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2009197425880801813473940127771375178297339725056379514619396215984222741632080144793815216742899 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH2) = N3.frac (-2009197425880801813473940127771375178297339725056379514619396215984222741632080144793815216742899) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2009197425880801813473940127771375178297339725056379514619396215984222741632080144793815216742899 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350428663501069361781704641390204723731148906463791327526642469074682032012173610608994929127792141 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH2)) = N3.frac (350428663501069361781704641390204723731148906463791327526642469074682032012173610608994929127792141) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350428663501069361781704641390204723731148906463791327526642469074682032012173610608994929127792141 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350428663501069361781704641390204723731148906463791327526642469074682032012173610608994929127792141 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH2)) = q11EdgeS003G030082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F00AtanDown ^ 2) 1 4 q11EdgeS003G030082F00AtanH2 q11EdgeS003G030082F00AtanH1 q11EdgeS003G030082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c7d9a724118a9728 : q11EdgeS003G030082F00AtanH0 = N3.frac (1274160995984455738413391012652814121117795733986954365490759453426765514912350228823155155597352680886863983000623500223579) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanH0_exact : hsum (-q11EdgeS003G030082F00AtanDown ^ 2) 0 6 = q11EdgeS003G030082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge8 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (-11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F00AtanH0 = N3.frac (1274160995984455738413391012652814121117795733986954365490759453426765514912350228823155155597352680886863983000623500223579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7d9a724118a9728
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F00AtanH1 = N3.frac (350428663501069361781704641390204723731148906463791327526642469074682032012173610608994929127792141) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a5f2e82cfd6e4c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-11564960548815511889401 : Int) * (350428663501069361781704641390204723731148906463791327526642469074682032012173610608994929127792141 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-4052693668564013466288977488676756675408633463511273360416928060855057985986162518519294276315545673908087125886508997541 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH1) = N3.frac (-4052693668564013466288977488676756675408633463511273360416928060855057985986162518519294276315545673908087125886508997541) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-4052693668564013466288977488676756675408633463511273360416928060855057985986162518519294276315545673908087125886508997541 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274160995984455738413391012652814121117795733986954365490759453426765514912350228823155155597352680886863983000623500223579 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH1)) = N3.frac (1274160995984455738413391012652814121117795733986954365490759453426765514912350228823155155597352680886863983000623500223579) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274160995984455738413391012652814121117795733986954365490759453426765514912350228823155155597352680886863983000623500223579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274160995984455738413391012652814121117795733986954365490759453426765514912350228823155155597352680886863983000623500223579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082F00AtanDown ^ 2)) * q11EdgeS003G030082F00AtanH1)) = q11EdgeS003G030082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F00AtanDown ^ 2) 0 5 q11EdgeS003G030082F00AtanH1 q11EdgeS003G030082F00AtanH0 q11EdgeS003G030082F00AtanH1_exact hBridge33
theorem q11EdgeS003G030082F00AtanP0_exact : (q11EdgeS003G030082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G030082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e4b4bd3d33964ec5 : q11EdgeS003G030082F00AtanP1 = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanP1_exact : (q11EdgeS003G030082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G030082F00AtanP1 = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4b4bd3d33964ec5
  have hBridge2 : q11EdgeS003G030082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge10 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11564960548815511889401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F00AtanP0 * (q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11564960548815511889401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11564960548815511889401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F00AtanP0 * (q11EdgeS003G030082F00AtanDown ^ 2)) = q11EdgeS003G030082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F00AtanDown ^ 2) 0 q11EdgeS003G030082F00AtanP0 q11EdgeS003G030082F00AtanP1 q11EdgeS003G030082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f2f200118423ae55 : q11EdgeS003G030082F00AtanP2 = N3.frac (133748312495659185959360068345250388856138801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanP2_exact : (q11EdgeS003G030082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G030082F00AtanP2 = N3.frac (133748312495659185959360068345250388856138801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f2f200118423ae55
  have hBridge2 : q11EdgeS003G030082F00AtanP1 = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4b4bd3d33964ec5
  have hBridge3 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge10 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11564960548815511889401 : Int) * (11564960548815511889401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (133748312495659185959360068345250388856138801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F00AtanP1 * (q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (133748312495659185959360068345250388856138801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133748312495659185959360068345250388856138801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (133748312495659185959360068345250388856138801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F00AtanP1 * (q11EdgeS003G030082F00AtanDown ^ 2)) = q11EdgeS003G030082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F00AtanDown ^ 2) 1 q11EdgeS003G030082F00AtanP1 q11EdgeS003G030082F00AtanP2 q11EdgeS003G030082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_740c7088bfae9be9 : q11EdgeS003G030082F00AtanP3 = N3.frac (1546793957482947245901325122092083730440011717377522656781016748201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanP3_exact : (q11EdgeS003G030082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G030082F00AtanP3 = N3.frac (1546793957482947245901325122092083730440011717377522656781016748201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_740c7088bfae9be9
  have hBridge2 : q11EdgeS003G030082F00AtanP2 = N3.frac (133748312495659185959360068345250388856138801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f2f200118423ae55
  have hBridge3 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge10 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133748312495659185959360068345250388856138801 : Int) * (11564960548815511889401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1546793957482947245901325122092083730440011717377522656781016748201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F00AtanP2 * (q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (1546793957482947245901325122092083730440011717377522656781016748201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1546793957482947245901325122092083730440011717377522656781016748201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1546793957482947245901325122092083730440011717377522656781016748201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F00AtanP2 * (q11EdgeS003G030082F00AtanDown ^ 2)) = q11EdgeS003G030082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F00AtanDown ^ 2) 2 q11EdgeS003G030082F00AtanP2 q11EdgeS003G030082F00AtanP3 q11EdgeS003G030082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_325d02a879351342 : q11EdgeS003G030082F00AtanP4 = N3.frac (17888611095436503144395048108659230569178304401045001880375725694911987187183222577717601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanP4_exact : (q11EdgeS003G030082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G030082F00AtanP4 = N3.frac (17888611095436503144395048108659230569178304401045001880375725694911987187183222577717601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_325d02a879351342
  have hBridge2 : q11EdgeS003G030082F00AtanP3 = N3.frac (1546793957482947245901325122092083730440011717377522656781016748201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_740c7088bfae9be9
  have hBridge3 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge10 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1546793957482947245901325122092083730440011717377522656781016748201 : Int) * (11564960548815511889401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17888611095436503144395048108659230569178304401045001880375725694911987187183222577717601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F00AtanP3 * (q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (17888611095436503144395048108659230569178304401045001880375725694911987187183222577717601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17888611095436503144395048108659230569178304401045001880375725694911987187183222577717601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17888611095436503144395048108659230569178304401045001880375725694911987187183222577717601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F00AtanP3 * (q11EdgeS003G030082F00AtanDown ^ 2)) = q11EdgeS003G030082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F00AtanDown ^ 2) 3 q11EdgeS003G030082F00AtanP3 q11EdgeS003G030082F00AtanP4 q11EdgeS003G030082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dcfcd11a1bdff210 : q11EdgeS003G030082F00AtanP5 = N3.frac (206881081591826596737205793711316101914823655845949712377284806200819821997289638722230212745727750353723047001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanP5_exact : (q11EdgeS003G030082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G030082F00AtanP5 = N3.frac (206881081591826596737205793711316101914823655845949712377284806200819821997289638722230212745727750353723047001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dcfcd11a1bdff210
  have hBridge2 : q11EdgeS003G030082F00AtanP4 = N3.frac (17888611095436503144395048108659230569178304401045001880375725694911987187183222577717601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_325d02a879351342
  have hBridge3 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge10 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17888611095436503144395048108659230569178304401045001880375725694911987187183222577717601 : Int) * (11564960548815511889401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (206881081591826596737205793711316101914823655845949712377284806200819821997289638722230212745727750353723047001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F00AtanP4 * (q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (206881081591826596737205793711316101914823655845949712377284806200819821997289638722230212745727750353723047001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206881081591826596737205793711316101914823655845949712377284806200819821997289638722230212745727750353723047001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (206881081591826596737205793711316101914823655845949712377284806200819821997289638722230212745727750353723047001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F00AtanP4 * (q11EdgeS003G030082F00AtanDown ^ 2)) = q11EdgeS003G030082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F00AtanDown ^ 2) 4 q11EdgeS003G030082F00AtanP4 q11EdgeS003G030082F00AtanP5 q11EdgeS003G030082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_69bf6d086adabc72 : q11EdgeS003G030082F00AtanP6 = N3.frac (2392571546905757612253163476612319618504962074462450102783906704006339054314157928423947715753394840606354713166636644682464236736401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanP6_exact : (q11EdgeS003G030082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G030082F00AtanP6 = N3.frac (2392571546905757612253163476612319618504962074462450102783906704006339054314157928423947715753394840606354713166636644682464236736401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_69bf6d086adabc72
  have hBridge2 : q11EdgeS003G030082F00AtanP5 = N3.frac (206881081591826596737205793711316101914823655845949712377284806200819821997289638722230212745727750353723047001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dcfcd11a1bdff210
  have hBridge3 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107540506549 : Int) * (-107540506549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11564960548815511889401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F00AtanDown ^ 2) = (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanDown) := pow_two q11EdgeS003G030082F00AtanDown
  have hBridge10 : (q11EdgeS003G030082F00AtanDown ^ 2) = N3.frac (11564960548815511889401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (206881081591826596737205793711316101914823655845949712377284806200819821997289638722230212745727750353723047001 : Int) * (11564960548815511889401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2392571546905757612253163476612319618504962074462450102783906704006339054314157928423947715753394840606354713166636644682464236736401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F00AtanP5 * (q11EdgeS003G030082F00AtanDown ^ 2)) = N3.frac (2392571546905757612253163476612319618504962074462450102783906704006339054314157928423947715753394840606354713166636644682464236736401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2392571546905757612253163476612319618504962074462450102783906704006339054314157928423947715753394840606354713166636644682464236736401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2392571546905757612253163476612319618504962074462450102783906704006339054314157928423947715753394840606354713166636644682464236736401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F00AtanP5 * (q11EdgeS003G030082F00AtanDown ^ 2)) = q11EdgeS003G030082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F00AtanDown ^ 2) 5 q11EdgeS003G030082F00AtanP5 q11EdgeS003G030082F00AtanP6 q11EdgeS003G030082F00AtanP5_exact hBridge19
def q11EdgeS003G030082F00AtanSeries : QI := ⟨((-2153472795539945179996744047810951495041645672153877237317749362186844959504387426174002090653434865228844225499971560714260030409935878747840886328084547938603 : Rat) / (6435 * 2 ^ 520)), ((-2153472795519602002702912757811696462117719078157779773354698124347542596211584500312184992582229650591281987232716116017333088224034050872381219086192652408533 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G030082F00AtanShifted : QI := ⟨((310658465583184371399775600790553098980856817070666018809169358217384772043788355763302216457719263908874220037030872507632708100087067755361898814595170046798961390142991557 : Rat) / (613689422607421875 * 2 ^ 520)), ((310658465585124447973911024731421048127111845379361452360593389856076152888119744067218772668844554906662736039200663229354914592483041647280896315460159530918749929271612219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G030082F00AtanPositive : QI := ⟨((2998109102766375113450798779249350160005664270896628055909089799668583440566837634876867791288282209591433953389064064543534973330335829125162499681484832489579095746749246661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2998109102768315190035466337471123945618686737054866289732770877090418382371331513157633657989339540969559390913292451890890157728912227545553653705286208225847968823396684603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G030082F00AtanValue : QI := ⟨((391237869257 : Rat) / 274877906944), ((782475738515 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_012e7c687892dc41 : q11EdgeS003G030082F00AtanSeries.lo = N3.frac (-2153472795539945179996744047810951495041645672153877237317749362186844959504387426174002090653434865228844225499971560714260030409935878747840886328084547938603) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2708008f037a92c1 : q11EdgeS003G030082F00AtanSeries.hi = N3.frac (-2153472795519602002702912757811696462117719078157779773354698124347542596211584500312184992582229650591281987232716116017333088224034050872381219086192652408533) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanSeries_exact : atser q11EdgeS003G030082F00AtanRatio = q11EdgeS003G030082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082F00AtanRatio q11EdgeS003G030082F00AtanDown q11EdgeS003G030082F00AtanUp q11EdgeS003G030082F00AtanH0 q11EdgeS003G030082F00AtanP6 q11EdgeS003G030082F00AtanSeries
    q11EdgeS003G030082F00AtanDown_exact q11EdgeS003G030082F00AtanUp_exact q11EdgeS003G030082F00AtanH0_exact q11EdgeS003G030082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F00AtanDown = N3.frac (-107540506549) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082F00AtanUp = N3.frac (-26885126637) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G030082F00AtanH0 = N3.frac (1274160995984455738413391012652814121117795733986954365490759453426765514912350228823155155597352680886863983000623500223579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7d9a724118a9728
  have hBridge7 : q11EdgeS003G030082F00AtanP6 = N3.frac (2392571546905757612253163476612319618504962074462450102783906704006339054314157928423947715753394840606354713166636644682464236736401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_69bf6d086adabc72
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-107540506549 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107540506548 rfl
  have hBridge11 : q11EdgeS003G030082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-107540506549 : Int) * (1274160995984455738413391012652814121117795733986954365490759453426765514912350228823155155597352680886863983000623500223579 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-137023918933146725039045907065487698855347991331268327822623156600224737348318956943738165573360219985976503291950776196877100413718871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanH0) = N3.frac (-137023918933146725039045907065487698855347991331268327822623156600224737348318956943738165573360219985976503291950776196877100413718871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G030082F00AtanDown) = N3.frac (107540506549) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-107540506549) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (107540506549 : Int) * (2392571546905757612253163476612319618504962074462450102783906704006339054314157928423947715753394840606354713166636644682464236736401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (257298356108969687186317929502594766267914055557725740933018442033998709607986167405095822574411548325210500162313704615777931276209218127190149 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G030082F00AtanDown) * q11EdgeS003G030082F00AtanP6) = N3.frac (257298356108969687186317929502594766267914055557725740933018442033998709607986167405095822574411548325210500162313704615777931276209218127190149) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (257298356108969687186317929502594766267914055557725740933018442033998709607986167405095822574411548325210500162313704615777931276209218127190149 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (257298356108969687186317929502594766267914055557725740933018442033998709607986167405095822574411548325210500162313704615777931276209218127190149 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G030082F00AtanDown) * q11EdgeS003G030082F00AtanP6) / (13 : Rat)) = N3.frac (257298356108969687186317929502594766267914055557725740933018442033998709607986167405095822574411548325210500162313704615777931276209218127190149) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-137023918933146725039045907065487698855347991331268327822623156600224737348318956943738165573360219985976503291950776196877100413718871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (257298356108969687186317929502594766267914055557725740933018442033998709607986167405095822574411548325210500162313704615777931276209218127190149 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2153472795539945179996744047810951495041645672153877237317749362186844959504387426174002090653434865228844225499971560714260030409935878747840886328084547938603 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanH0) - (((-q11EdgeS003G030082F00AtanDown) * q11EdgeS003G030082F00AtanP6) / (13 : Rat))) = N3.frac (-2153472795539945179996744047810951495041645672153877237317749362186844959504387426174002090653434865228844225499971560714260030409935878747840886328084547938603) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-137023918933146725039045907065487698855347991331268327822623156600224737348318956943738165573360219985976503291950776196877100413718871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (257298356108969687186317929502594766267914055557725740933018442033998709607986167405095822574411548325210500162313704615777931276209218127190149 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2153472795539690454624196167820637040291438103335272002402747213703321271246773767451490184347703820364495558067129602319099339842366258595877439202138629691093 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanH0) + (((-q11EdgeS003G030082F00AtanDown) * q11EdgeS003G030082F00AtanP6) / (13 : Rat))) = N3.frac (-2153472795539690454624196167820637040291438103335272002402747213703321271246773767451490184347703820364495558067129602319099339842366258595877439202138629691093) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-26885126637 : Int) * 1099511627776 - (-107540506549 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G030082F00AtanUp - q11EdgeS003G030082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-2153472795539690454624196167820637040291438103335272002402747213703321271246773767451490184347703820364495558067129602319099339842366258595877439202138629691093 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2153472795519602002702912757811696462117719078157779773354698124347542596211584500312184992582229650591281987232716116017333088224034050872381219086192652408533 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanH0) + (((-q11EdgeS003G030082F00AtanDown) * q11EdgeS003G030082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G030082F00AtanUp - q11EdgeS003G030082F00AtanDown)) = N3.frac (-2153472795519602002702912757811696462117719078157779773354698124347542596211584500312184992582229650591281987232716116017333088224034050872381219086192652408533) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G030082F00AtanSeries.lo = N3.frac (-2153472795539945179996744047810951495041645672153877237317749362186844959504387426174002090653434865228844225499971560714260030409935878747840886328084547938603) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_012e7c687892dc41
  have hBridge53 : q11EdgeS003G030082F00AtanSeries.hi = N3.frac (-2153472795519602002702912757811696462117719078157779773354698124347542596211584500312184992582229650591281987232716116017333088224034050872381219086192652408533) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2708008f037a92c1
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-2153472795539945179996744047810951495041645672153877237317749362186844959504387426174002090653434865228844225499971560714260030409935878747840886328084547938603 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2153472795539945179996744047810951495041645672153877237317749362186844959504387426174002090653434865228844225499971560714260030409935878747840886328084547938603 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanH0) - (((-q11EdgeS003G030082F00AtanDown) * q11EdgeS003G030082F00AtanP6) / (13 : Rat))) = q11EdgeS003G030082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-2153472795519602002702912757811696462117719078157779773354698124347542596211584500312184992582229650591281987232716116017333088224034050872381219086192652408533 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2153472795519602002702912757811696462117719078157779773354698124347542596211584500312184992582229650591281987232716116017333088224034050872381219086192652408533 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G030082F00AtanDown * q11EdgeS003G030082F00AtanH0) + (((-q11EdgeS003G030082F00AtanDown) * q11EdgeS003G030082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G030082F00AtanUp - q11EdgeS003G030082F00AtanDown)) = q11EdgeS003G030082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_997515facc2db978 : q11EdgeS003G030082F00AtanShifted.lo = N3.frac (310658465583184371399775600790553098980856817070666018809169358217384772043788355763302216457719263908874220037030872507632708100087067755361898814595170046798961390142991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_765fe5820354c436 : q11EdgeS003G030082F00AtanShifted.hi = N3.frac (310658465585124447973911024731421048127111845379361452360593389856076152888119744067218772668844554906662736039200663229354914592483041647280896315460159530918749929271612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanShifted_exact : atanS q11EdgeS003G030082F00AtanReduced = q11EdgeS003G030082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082F00AtanReduced q11EdgeS003G030082F00AtanRatio q11EdgeS003G030082F00AtanIndex q11EdgeS003G030082F00AtanSeries q11EdgeS003G030082F00AtanShifted
    q11EdgeS003G030082F00AtanIndex_exact q11EdgeS003G030082F00AtanRatio_exact q11EdgeS003G030082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G030082F00AtanSeries.lo = N3.frac (-2153472795539945179996744047810951495041645672153877237317749362186844959504387426174002090653434865228844225499971560714260030409935878747840886328084547938603) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_012e7c687892dc41
  have hBridge9 : q11EdgeS003G030082F00AtanSeries.hi = N3.frac (-2153472795519602002702912757811696462117719078157779773354698124347542596211584500312184992582229650591281987232716116017333088224034050872381219086192652408533) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2708008f037a92c1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2153472795539945179996744047810951495041645672153877237317749362186844959504387426174002090653434865228844225499971560714260030409935878747840886328084547938603 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (310658465583184371399775600790553098980856817070666018809169358217384772043788355763302216457719263908874220037030872507632708100087067755361898814595170046798961390142991557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G030082F00AtanSeries.lo) = N3.frac (310658465583184371399775600790553098980856817070666018809169358217384772043788355763302216457719263908874220037030872507632708100087067755361898814595170046798961390142991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2153472795519602002702912757811696462117719078157779773354698124347542596211584500312184992582229650591281987232716116017333088224034050872381219086192652408533 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (310658465585124447973911024731421048127111845379361452360593389856076152888119744067218772668844554906662736039200663229354914592483041647280896315460159530918749929271612219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G030082F00AtanSeries.hi) = N3.frac (310658465585124447973911024731421048127111845379361452360593389856076152888119744067218772668844554906662736039200663229354914592483041647280896315460159530918749929271612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G030082F00AtanShifted.lo = N3.frac (310658465583184371399775600790553098980856817070666018809169358217384772043788355763302216457719263908874220037030872507632708100087067755361898814595170046798961390142991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_997515facc2db978
  have hBridge21 : q11EdgeS003G030082F00AtanShifted.hi = N3.frac (310658465585124447973911024731421048127111845379361452360593389856076152888119744067218772668844554906662736039200663229354914592483041647280896315460159530918749929271612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_765fe5820354c436
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (310658465583184371399775600790553098980856817070666018809169358217384772043788355763302216457719263908874220037030872507632708100087067755361898814595170046798961390142991557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (310658465583184371399775600790553098980856817070666018809169358217384772043788355763302216457719263908874220037030872507632708100087067755361898814595170046798961390142991557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G030082F00AtanSeries.lo) = q11EdgeS003G030082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (310658465585124447973911024731421048127111845379361452360593389856076152888119744067218772668844554906662736039200663229354914592483041647280896315460159530918749929271612219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (310658465585124447973911024731421048127111845379361452360593389856076152888119744067218772668844554906662736039200663229354914592483041647280896315460159530918749929271612219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G030082F00AtanSeries.hi) = q11EdgeS003G030082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G030082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_89b1b9e3a97f39ca : q11EdgeS003G030082F00AtanPositive.lo = N3.frac (2998109102766375113450798779249350160005664270896628055909089799668583440566837634876867791288282209591433953389064064543534973330335829125162499681484832489579095746749246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6de2c2f10fc94b3 : q11EdgeS003G030082F00AtanPositive.hi = N3.frac (2998109102768315190035466337471123945618686737054866289732770877090418382371331513157633657989339540969559390913292451890890157728912227545553653705286208225847968823396684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F00AtanPositive_exact : atanP q11EdgeS003G030082F00AtanMagnitude = q11EdgeS003G030082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082F00AtanMagnitude q11EdgeS003G030082F00AtanReduced q11EdgeS003G030082F00AtanShifted q11EdgeS003G030082F00AtanPositive
    q11EdgeS003G030082F00AtanReduced_exact q11EdgeS003G030082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F00AtanMagnitude = N3.frac (42418606064604761) (6301704296875000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6301704296875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6301704296874999 rfl
  have hInt7 : (1 : Int) * 6301704296875000 < (42418606064604761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36116901767729760 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082F00AtanShifted.lo = N3.frac (310658465583184371399775600790553098980856817070666018809169358217384772043788355763302216457719263908874220037030872507632708100087067755361898814595170046798961390142991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_997515facc2db978
  have hBridge24 : q11EdgeS003G030082F00AtanShifted.hi = N3.frac (310658465585124447973911024731421048127111845379361452360593389856076152888119744067218772668844554906662736039200663229354914592483041647280896315460159530918749929271612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_765fe5820354c436
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (310658465585124447973911024731421048127111845379361452360593389856076152888119744067218772668844554906662736039200663229354914592483041647280896315460159530918749929271612219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2998109102766375113450798779249350160005664270896628055909089799668583440566837634876867791288282209591433953389064064543534973330335829125162499681484832489579095746749246661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082F00AtanShifted.hi) = N3.frac (2998109102766375113450798779249350160005664270896628055909089799668583440566837634876867791288282209591433953389064064543534973330335829125162499681484832489579095746749246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (310658465583184371399775600790553098980856817070666018809169358217384772043788355763302216457719263908874220037030872507632708100087067755361898814595170046798961390142991557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2998109102768315190035466337471123945618686737054866289732770877090418382371331513157633657989339540969559390913292451890890157728912227545553653705286208225847968823396684603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082F00AtanShifted.lo) = N3.frac (2998109102768315190035466337471123945618686737054866289732770877090418382371331513157633657989339540969559390913292451890890157728912227545553653705286208225847968823396684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082F00AtanPositive.lo = N3.frac (2998109102766375113450798779249350160005664270896628055909089799668583440566837634876867791288282209591433953389064064543534973330335829125162499681484832489579095746749246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89b1b9e3a97f39ca
  have hBridge46 : q11EdgeS003G030082F00AtanPositive.hi = N3.frac (2998109102768315190035466337471123945618686737054866289732770877090418382371331513157633657989339540969559390913292451890890157728912227545553653705286208225847968823396684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6de2c2f10fc94b3
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2998109102766375113450798779249350160005664270896628055909089799668583440566837634876867791288282209591433953389064064543534973330335829125162499681484832489579095746749246661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2998109102766375113450798779249350160005664270896628055909089799668583440566837634876867791288282209591433953389064064543534973330335829125162499681484832489579095746749246661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082F00AtanShifted.hi) = q11EdgeS003G030082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2998109102768315190035466337471123945618686737054866289732770877090418382371331513157633657989339540969559390913292451890890157728912227545553653705286208225847968823396684603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2998109102768315190035466337471123945618686737054866289732770877090418382371331513157633657989339540969559390913292451890890157728912227545553653705286208225847968823396684603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082F00AtanShifted.lo) = q11EdgeS003G030082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082F00AtanValue_exact : atanI q11EdgeS003G030082F00AtanArgument = q11EdgeS003G030082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082F00AtanArgument q11EdgeS003G030082F00AtanMagnitude q11EdgeS003G030082F00AtanPositive q11EdgeS003G030082F00AtanValue
    q11EdgeS003G030082F00AtanMagnitude_exact q11EdgeS003G030082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F00AtanArgument = N3.frac (42418606064604761) (6301704296875000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6301704296875000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6301704296874999 rfl
  have hInt7 : (0 : Int) * 6301704296875000 ≤ (42418606064604761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42418606064604761 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082F00AtanPositive.lo = N3.frac (2998109102766375113450798779249350160005664270896628055909089799668583440566837634876867791288282209591433953389064064543534973330335829125162499681484832489579095746749246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89b1b9e3a97f39ca
  have hBridge10 : q11EdgeS003G030082F00AtanPositive.hi = N3.frac (2998109102768315190035466337471123945618686737054866289732770877090418382371331513157633657989339540969559390913292451890890157728912227545553653705286208225847968823396684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6de2c2f10fc94b3
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1564951477028 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2998109102766375113450798779249350160005664270896628055909089799668583440566837634876867791288282209591433953389064064543534973330335829125162499681484832489579095746749246661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 535678338599098416447221703661109951648794867464349877647128665218016738162009682100469852902438056175506304892506795281810245057392815680592763341913353610422456737842855936 rfl
  have hInt13 : (2998109102766375113450798779249350160005664270896628055909089799668583440566837634876867791288282209591433953389064064543534973330335829125162499681484832489579095746749246661 : Int) * 1099511627776 < ((1564951477028 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1570748517582068876906265866247450102802614289164362314385369330151845359824398393966914451509281268951089276343578110412621059529884434749224144161850102389577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G030082F00AtanPositive.lo) = N3.frac (1564951477028) 1099511627776 := root129_rdn_cert (1564951477028 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1564951477030 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2998109102768315190035466337471123945618686737054866289732770877090418382371331513157633657989339540969559390913292451890890157728912227545553653705286208225847968823396684603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 562388246035860747335481159172531686099779374710519697985848938101449500487692054452067152352059902825456334334363416098754344769908476591758738931329014916188161206206332927 rfl
  have hInt17 : (2998109102768315190035466337471123945618686737054866289732770877090418382371331513157633657989339540969559390913292451890890157728912227545553653705286208225847968823396684603 : Int) * 1099511627776 ≤ (1564951477030 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1544038610145306546018006410736028368351629781918192494046649057268412597498716021615317152059659422301139246901721489595676959817368773838058168572434441083811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G030082F00AtanPositive.hi) = N3.frac (1564951477030) 1099511627776 := root129_rup_cert (1564951477030 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082F00AtanValue.lo = N3.frac (391237869257) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G030082F00AtanValue.hi = N3.frac (782475738515) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1564951477028 : Int) * 274877906944 = (391237869257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082F00AtanPositive.lo) = q11EdgeS003G030082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1564951477030 : Int) * 549755813888 = (782475738515 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082F00AtanPositive.hi) = q11EdgeS003G030082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082F00 : EV := ⟨⟨((25014453041 : Rat) / 34359738368), ((800462497317 : Rat) / 1099511627776)⟩, ⟨((1151086123149 : Rat) / 1099511627776), ((575543061575 : Rat) / 549755813888)⟩, ⟨((391237869257 : Rat) / 274877906944), ((782475738515 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G030082F00AtU_exact : edge q11EdgeS003G030082F00U q11EdgeS003G030082Y = q11EdgeS003G030082F00 := by
  refine q11Edge082_exact q11EdgeS003G030082F00U q11EdgeS003G030082Y q11EdgeS003G030082F00LogArgument q11EdgeS003G030082F00AtanArgument q11EdgeS003G030082F00LogValue q11EdgeS003G030082F00AtanValue q11EdgeS003G030082F00
    q11EdgeS003G030082F00LogArgument_exact q11EdgeS003G030082F00AtanArgument_exact q11EdgeS003G030082F00LogValue_exact q11EdgeS003G030082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F00U = N3.frac (890790727356699981) (316118710728845000) := rfl
  have hBridge5 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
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
  have hInt17 : 0 < (316118710728845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316118710728844999 rfl
  have hInt18 : (0 : Int) * 316118710728845000 ≤ (890790727356699981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 890790727356699981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082F00LogValue.lo = N3.frac (1151086123149) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G030082F00LogValue.hi = N3.frac (575543061575) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1151086123149 : Int) * (1099511627776 : Int) = (1151086123149 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.lo) = N3.frac (1151086123149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (575543061575 : Int) * (549755813888 : Int) = (575543061575 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.hi) = N3.frac (575543061575) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082F00AtanValue.lo = N3.frac (391237869257) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G030082F00AtanValue.hi = N3.frac (782475738515) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1151086123149 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (51574495373 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.lo) - (1 : Rat)) = N3.frac (51574495373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (890790727356699981 : Int) * (51574495373 : Int) * (347576198203922841306398720000 : Int) = (45942082246369427690633687913 : Int) * 316118710728845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.lo) - (1 : Rat))) = N3.frac (45942082246369427690633687913) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (17378809910196142065319936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (391237869257 : Int) * (17378809910196142065319936 : Int) = (10354954519547636727421875 : Int) * 63223742145769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082F00AtanValue.lo) = N3.frac (10354954519547636727421875) (17378809910196142065319936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (17378809910196142065319936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((45942082246369427690633687913 : Int) * 17378809910196142065319936 + (10354954519547636727421875 : Int) * 347576198203922841306398720000) * (347576198203922841306398720000 : Int) = (253041172637322162239071187913 : Int) * 347576198203922841306398720000 * 17378809910196142065319936 := rfl
  have hBridge57 : ((q11EdgeS003G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F00AtanValue.lo)) = N3.frac (253041172637322162239071187913) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((575543061575 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (25787247687 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.hi) - (1 : Rat)) = N3.frac (25787247687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173788099101961420653199360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (890790727356699981 : Int) * (25787247687 : Int) * (173788099101961420653199360000 : Int) = (22971041123630109208995193947 : Int) * 316118710728845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.hi) - (1 : Rat))) = N3.frac (22971041123630109208995193947) (173788099101961420653199360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (782475738515 : Int) * (34757619820392284130639872 : Int) = (20709909039121740612890625 : Int) * 63223742145769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082F00AtanValue.hi) = N3.frac (20709909039121740612890625) (34757619820392284130639872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173788099101961420653199360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173788099101961420653199360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((22971041123630109208995193947 : Int) * 34757619820392284130639872 + (20709909039121740612890625 : Int) * 173788099101961420653199360000) * (173788099101961420653199360000 : Int) = (126520586319238812273448318947 : Int) * 173788099101961420653199360000 * 34757619820392284130639872 := rfl
  have hBridge77 : ((q11EdgeS003G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F00AtanValue.hi)) = N3.frac (126520586319238812273448318947) (173788099101961420653199360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347576198203922841306398720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (800462497312 : Int) * 347576198203922841306398720000 ≤ (253041172637322162239071187913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287154906122534712164365631488 rfl
  have hInt80 : (253041172637322162239071187913 : Int) * 1099511627776 < ((800462497312 : Int)+1) * 347576198203922841306398720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60421292081388129142033088511 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F00AtanValue.lo))) = N3.frac (800462497312) 1099511627776 := root129_rdn_cert (800462497312 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173788099101961420653199360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((800462497317 : Int)-1) * 173788099101961420653199360000 < (126520586319238812273448318947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83647178108908719213874511871 rfl
  have hInt84 : (126520586319238812273448318947 : Int) * 1099511627776 ≤ (800462497317 : Int) * 173788099101961420653199360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90140920993052701439324848128 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F00AtanValue.hi))) = N3.frac (800462497317) 1099511627776 := root129_rup_cert (800462497317 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082F00.g.lo = N3.frac (25014453041) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (800462497312 : Int) * 34359738368 = (25014453041 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F00AtanValue.lo))) = q11EdgeS003G030082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082F00.g.hi = N3.frac (800462497317) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (800462497317 : Int) * 1099511627776 = (800462497317 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F00AtanValue.hi))) = q11EdgeS003G030082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082F00.l.lo = N3.frac (1151086123149) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1151086123149 : Int) * 1099511627776 = (1151086123149 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.lo) = q11EdgeS003G030082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082F00.l.hi = N3.frac (575543061575) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (575543061575 : Int) * 549755813888 = (575543061575 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F00LogValue.hi) = q11EdgeS003G030082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082F00.a.lo = N3.frac (391237869257) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (391237869257 : Int) * 274877906944 = (391237869257 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G030082F00AtanValue.lo = q11EdgeS003G030082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082F00.a.hi = N3.frac (782475738515) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (782475738515 : Int) * 549755813888 = (782475738515 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G030082F00AtanValue.hi = q11EdgeS003G030082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082F00_exact : edge (q11EdgeS003G030082X + frequencyEdge 0) q11EdgeS003G030082Y = q11EdgeS003G030082F00 := by
  rw [q11EdgeS003G030082F00U_exact]
  exact q11EdgeS003G030082F00AtU_exact

end Li2Lean.P0.Q11Data
end
