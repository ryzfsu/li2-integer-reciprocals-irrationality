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
def q11EdgeS003G030082P01U : Rat := ((307093427734480303 : Rat) / 158059355364422500)
def q11EdgeS003G030082P01LogArgument : Rat := ((98684563701951601568355987651221809 : Rat) / 24982759818216795727778758506250000)
def q11EdgeS003G030082P01AtanArgument : Rat := ((43870489676354329 : Rat) / 9452556445312500)
theorem q11EdgeS003G030082P01U_exact : q11EdgeS003G030082X - pinnedEdge 1 = q11EdgeS003G030082P01U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 32 - (12 : Int) * 316118710728845000) * (158059355364422500 : Int) = (307093427734480303 : Int) * 316118710728845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G030082X - pinnedEdge 1) = N3.frac (307093427734480303) (158059355364422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082P01U = N3.frac (307093427734480303) (158059355364422500) := rfl
  have hInt9 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (307093427734480303 : Int) * 158059355364422500 = (307093427734480303 : Int) * 158059355364422500 := rfl
  have hBridge12 : (q11EdgeS003G030082X - pinnedEdge 1) = q11EdgeS003G030082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082P01LogArgument_exact : q11EdgeS003G030082P01U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082P01LogArgument := by
  have hBridge1 : q11EdgeS003G030082P01U = N3.frac (307093427734480303) (158059355364422500) := rfl
  have hInt2 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (307093427734480303 : Int) * (307093427734480303 : Int) * (24982759818216795727778758506250000 : Int) = (94306373357712476163998077494971809 : Int) * 158059355364422500 * 158059355364422500 := rfl
  have hBridge6 : (q11EdgeS003G030082P01U * q11EdgeS003G030082P01U) = N3.frac (94306373357712476163998077494971809) (24982759818216795727778758506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01U ^ 2) = (q11EdgeS003G030082P01U * q11EdgeS003G030082P01U) := pow_two q11EdgeS003G030082P01U
  have hBridge8 : (q11EdgeS003G030082P01U ^ 2) = N3.frac (94306373357712476163998077494971809) (24982759818216795727778758506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt10 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26467158046875 : Int) * (26467158046875 : Int) * (3997241570914687316444601361 : Int) = (700510455078260064697265625 : Int) * 63223742145769 * 63223742145769 := rfl
  have hBridge14 : (q11EdgeS003G030082Y * q11EdgeS003G030082Y) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G030082Y ^ 2) = (q11EdgeS003G030082Y * q11EdgeS003G030082Y) := pow_two q11EdgeS003G030082Y
  have hBridge16 : (q11EdgeS003G030082Y ^ 2) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := hBridge15.trans hBridge14
  have hInt17 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((94306373357712476163998077494971809 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 24982759818216795727778758506250000) * (24982759818216795727778758506250000 : Int) = (98684563701951601568355987651221809 : Int) * 24982759818216795727778758506250000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082P01U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (98684563701951601568355987651221809) (24982759818216795727778758506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082P01LogArgument = N3.frac (98684563701951601568355987651221809) (24982759818216795727778758506250000) := rfl
  have hInt23 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98684563701951601568355987651221809 : Int) * 24982759818216795727778758506250000 = (98684563701951601568355987651221809 : Int) * 24982759818216795727778758506250000 := rfl
  have hBridge26 : ((q11EdgeS003G030082P01U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082P01AtanArgument_exact : q11EdgeS003G030082P01U / q11EdgeS003G030082Y = q11EdgeS003G030082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G030082P01U = N3.frac (307093427734480303) (158059355364422500) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9452556445312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (307093427734480303 : Int) * 63223742145769 * (9452556445312500 : Int) = (43870489676354329 : Int) * 158059355364422500 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082P01U / q11EdgeS003G030082Y) = N3.frac (43870489676354329) (9452556445312500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082P01AtanArgument = N3.frac (43870489676354329) (9452556445312500) := rfl
  have hInt10 : (9452556445312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9452556445312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (43870489676354329 : Int) * 9452556445312500 = (43870489676354329 : Int) * 9452556445312500 := rfl
  have hBridge13 : (q11EdgeS003G030082P01U / q11EdgeS003G030082Y) = q11EdgeS003G030082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082P01LogK : Int := 2
def q11EdgeS003G030082P01LogDown : Rat := ((1085797026247 : Rat) / 1099511627776)
def q11EdgeS003G030082P01LogUp : Rat := ((135724628281 : Rat) / 137438953472)
def q11EdgeS003G030082P01LogY : Rat := ((-13714601529 : Rat) / 2185308654023)
theorem q11EdgeS003G030082P01LogK_exact : logRed q11EdgeS003G030082P01LogArgument = q11EdgeS003G030082P01LogK := by
  have hBridge1 : q11EdgeS003G030082P01LogArgument = N3.frac (98684563701951601568355987651221809) (24982759818216795727778758506250000) := rfl
  have hInt2 : (24982759818216795727778758506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1912843136417608314694695193948911 : Int) * 98684563701951601568355987651221809 + (7555934241100114751755331630434348 : Int) * 24982759818216795727778758506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082P01LogArgument.num = (98684563701951601568355987651221809 : Int) ∧ q11EdgeS003G030082P01LogArgument.den = (24982759818216795727778758506250000 : Nat) := N3.canonical hInt2 (-1912843136417608314694695193948911) (7555934241100114751755331630434348) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 116 ≤ 98684563701951601568355987651221809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (98684563701951601568355987651221809 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 98684563701951601568355987651221809 = 116 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 114 ≤ 24982759818216795727778758506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24982759818216795727778758506250000 : Nat) < 2 ^ (114 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24982759818216795727778758506250000 = 114 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98684563701951601568355987651221809 : Int) * 1 * (99931039272867182911115034025000000 : Int) = (98684563701951601568355987651221809 : Int) * 24982759818216795727778758506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082P01LogArgument / pow2z (2 : Int)) = N3.frac (98684563701951601568355987651221809) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (98684563701951601568355987651221809 : Int) * 3 ≤ (4 : Int) * 99931039272867182911115034025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103670465985613926939392173146334573 rfl
  have hBridge42 : (q11EdgeS003G030082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt45 : (2 : Int) * 99931039272867182911115034025000000 ≤ (98684563701951601568355987651221809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96191612560120438882837894903665427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G030082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (116 : Int) - 114 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G030082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 98684563701951601568355987651221809 : Int) - (Nat.log2 24982759818216795727778758506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G030082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G030082P01LogDown_exact : rdn (q11EdgeS003G030082P01LogArgument / pow2z q11EdgeS003G030082P01LogK) = q11EdgeS003G030082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G030082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P01LogArgument = N3.frac (98684563701951601568355987651221809) (24982759818216795727778758506250000) := rfl
  have hInt10 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98684563701951601568355987651221809 : Int) * 1 * (99931039272867182911115034025000000 : Int) = (98684563701951601568355987651221809 : Int) * 24982759818216795727778758506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P01LogArgument / pow2z q11EdgeS003G030082P01LogK) = N3.frac (98684563701951601568355987651221809) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99931039272867182911115034025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085797026247 : Int) * 99931039272867182911115034025000000 ≤ (98684563701951601568355987651221809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45813550108366047351823114646366784 rfl
  have hInt18 : (98684563701951601568355987651221809 : Int) * 1099511627776 < ((1085797026247 : Int)+1) * 99931039272867182911115034025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54117489164501135559291919378633215 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082P01LogArgument / pow2z q11EdgeS003G030082P01LogK)) = N3.frac (1085797026247) 1099511627776 := root129_rdn_cert (1085797026247 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P01LogDown = N3.frac (1085797026247) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085797026247 : Int) * 1099511627776 = (1085797026247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082P01LogArgument / pow2z q11EdgeS003G030082P01LogK)) = q11EdgeS003G030082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P01LogUp_exact : rup (q11EdgeS003G030082P01LogArgument / pow2z q11EdgeS003G030082P01LogK) = q11EdgeS003G030082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G030082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P01LogArgument = N3.frac (98684563701951601568355987651221809) (24982759818216795727778758506250000) := rfl
  have hInt10 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98684563701951601568355987651221809 : Int) * 1 * (99931039272867182911115034025000000 : Int) = (98684563701951601568355987651221809 : Int) * 24982759818216795727778758506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P01LogArgument / pow2z q11EdgeS003G030082P01LogK) = N3.frac (98684563701951601568355987651221809) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99931039272867182911115034025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085797026248 : Int)-1) * 99931039272867182911115034025000000 < (98684563701951601568355987651221809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45813550108366047351823114646366783 rfl
  have hInt18 : (98684563701951601568355987651221809 : Int) * 1099511627776 ≤ (1085797026248 : Int) * 99931039272867182911115034025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54117489164501135559291919378633216 rfl
  have hBridge19 : (rup (q11EdgeS003G030082P01LogArgument / pow2z q11EdgeS003G030082P01LogK)) = N3.frac (1085797026248) 1099511627776 := root129_rup_cert (1085797026248 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P01LogUp = N3.frac (135724628281) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085797026248 : Int) * 137438953472 = (135724628281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082P01LogArgument / pow2z q11EdgeS003G030082P01LogK)) = q11EdgeS003G030082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P01LogY_exact : logCoordinate q11EdgeS003G030082P01LogDown = q11EdgeS003G030082P01LogY := by
  have hBridge1 : q11EdgeS003G030082P01LogDown = N3.frac (1085797026247) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1085797026247 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13714601529 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082P01LogDown - (1 : Rat)) = N3.frac (-13714601529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1085797026247 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185308654023 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082P01LogDown + (1 : Rat)) = N3.frac (2185308654023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13714601529 : Int) * 1099511627776 * (2185308654023 : Int) = (-13714601529 : Int) * 1099511627776 * (2185308654023 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082P01LogDown - (1 : Rat)) / (q11EdgeS003G030082P01LogDown + (1 : Rat))) = N3.frac (-13714601529) (2185308654023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082P01LogDown = ((q11EdgeS003G030082P01LogDown - (1 : Rat)) / (q11EdgeS003G030082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082P01LogDown = N3.frac (-13714601529) (2185308654023) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt23 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13714601529 : Int) * 2185308654023 = (-13714601529 : Int) * 2185308654023 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082P01LogDown = q11EdgeS003G030082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082P01LogH0 : Rat := ((956300289515566639077080425141892792196573199955194725285789356503854776135323032457058387021809699657219579169000008755774028 : Rat) / 956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865)
def q11EdgeS003G030082P01LogH1 : Rat := ((200250347080495379880466381761164190033318487449154423008649344012321945336370449738206051400615436129 : Rat) / 600736844503924231294125790120072012518131837136857361631018686471417347094364374128885026964791119555)
def q11EdgeS003G030082P01LogH2 : Rat := ((8386478865505167257298630375374324401415162834727665197235572677580277484128 : Rat) / 41931214649395599602652645553741617930108381358032208349409520907741357637265)
def q11EdgeS003G030082P01LogH3 : Rat := ((250874853402554558777538840770748909904815742910935 : Rat) / 1756070177542309304119877344347929605327304100691757)
def q11EdgeS003G030082P01LogH4 : Rat := ((52533005859481868297170388 : Rat) / 472781817421433775494368371)
def q11EdgeS003G030082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P01LogP1 : Rat := ((188090295099249137841 : Rat) / 4775573913347815914084529)
def q11EdgeS003G030082P01LogP2 : Rat := ((35377959110522624239869097552181818141281 : Rat) / 22806106201848172780777627848674410458796157151841)
def q11EdgeS003G030082P01LogP3 : Rat := ((6654250769107369937744651006705471978582663926892992381314321 : Rat) / 108912245842585972993902975464263942675606185345538203504959794565561967889)
def q11EdgeS003G030082P01LogP4 : Rat := ((1251599990825810750076240666003477658990797743586475182327344072324722877676320961 : Rat) / 520118480089977689432143541229499577937776482369573473273609252356205495319795994916783573129689281)
def q11EdgeS003G030082P01LogP5 : Rat := ((235413811620644257607276605914486995024757346639056153257894782204190640872978818267796855840046585201 : Rat) / 2483864245367812830988911966460013001326100447288669836068831448582761397425936530225367498284479364221936069460097339233649)
def q11EdgeS003G030082P01LogP6 : Rat := ((44279053298166024342621180477544312372891697260771353491999742892578988338496034180585702921560694020853913677475399691041 : Rat) / 11861877294475885558501810626068000837044248208210422527718909403831210900824547256944872635374773715930233147010877196712072852788449254478267116321)
theorem q11EdgeS003G030082P01LogH6_exact : hsum (q11EdgeS003G030082P01LogY ^ 2) 6 0 = q11EdgeS003G030082P01LogH6 := by
  have hBridge1 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt2 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge6 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge8 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082P01LogH5_exact : hsum (q11EdgeS003G030082P01LogY ^ 2) 5 1 = q11EdgeS003G030082P01LogH5 := by
  have hBridge1 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt2 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge6 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge8 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188090295099249137841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4775573913347815914084529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH6)) = q11EdgeS003G030082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P01LogY ^ 2) 5 0 q11EdgeS003G030082P01LogH6 q11EdgeS003G030082P01LogH5 q11EdgeS003G030082P01LogH6_exact hBridge32
theorem q11EdgeS003G030082P01LogH4_exact : hsum (q11EdgeS003G030082P01LogY ^ 2) 4 2 = q11EdgeS003G030082P01LogH4 := by
  have hBridge1 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt2 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge6 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge8 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P01LogH4 = N3.frac (52533005859481868297170388) (472781817421433775494368371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52531313046825975054929819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188090295099249137841 : Int) * (1 : Int) * (52531313046825975054929819 : Int) = (188090295099249137841 : Int) * 4775573913347815914084529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH5) = N3.frac (188090295099249137841) (52531313046825975054929819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52531313046825975054929819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472781817421433775494368371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52531313046825975054929819 + (188090295099249137841 : Int) * 9) * (472781817421433775494368371 : Int) = (52533005859481868297170388 : Int) * 9 * 52531313046825975054929819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH5)) = N3.frac (52533005859481868297170388) (472781817421433775494368371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472781817421433775494368371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472781817421433775494368371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52533005859481868297170388 : Int) * 472781817421433775494368371 = (52533005859481868297170388 : Int) * 472781817421433775494368371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH5)) = q11EdgeS003G030082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P01LogY ^ 2) 4 1 q11EdgeS003G030082P01LogH5 q11EdgeS003G030082P01LogH4 q11EdgeS003G030082P01LogH5_exact hBridge32
theorem q11EdgeS003G030082P01LogH3_exact : hsum (q11EdgeS003G030082P01LogY ^ 2) 3 3 = q11EdgeS003G030082P01LogH3 := by
  have hBridge1 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt2 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge6 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge8 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P01LogH3 = N3.frac (250874853402554558777538840770748909904815742910935) (1756070177542309304119877344347929605327304100691757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P01LogH4 = N3.frac (52533005859481868297170388) (472781817421433775494368371) := rfl
  have hInt19 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472781817421433775494368371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250867168220329900588553906335418515046757728670251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188090295099249137841 : Int) * (52533005859481868297170388 : Int) * (250867168220329900588553906335418515046757728670251 : Int) = (1097883174951169854990633618627836865430605812 : Int) * 4775573913347815914084529 * 472781817421433775494368371 := rfl
  have hBridge23 : ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH4) = N3.frac (1097883174951169854990633618627836865430605812) (250867168220329900588553906335418515046757728670251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250867168220329900588553906335418515046757728670251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1756070177542309304119877344347929605327304100691757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 250867168220329900588553906335418515046757728670251 + (1097883174951169854990633618627836865430605812 : Int) * 7) * (1756070177542309304119877344347929605327304100691757 : Int) = (250874853402554558777538840770748909904815742910935 : Int) * 7 * 250867168220329900588553906335418515046757728670251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH4)) = N3.frac (250874853402554558777538840770748909904815742910935) (1756070177542309304119877344347929605327304100691757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1756070177542309304119877344347929605327304100691757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1756070177542309304119877344347929605327304100691757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (250874853402554558777538840770748909904815742910935 : Int) * 1756070177542309304119877344347929605327304100691757 = (250874853402554558777538840770748909904815742910935 : Int) * 1756070177542309304119877344347929605327304100691757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH4)) = q11EdgeS003G030082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P01LogY ^ 2) 3 2 q11EdgeS003G030082P01LogH4 q11EdgeS003G030082P01LogH3 q11EdgeS003G030082P01LogH4_exact hBridge32
theorem q11EdgeS003G030082P01LogH2_exact : hsum (q11EdgeS003G030082P01LogY ^ 2) 2 4 = q11EdgeS003G030082P01LogH2 := by
  have hBridge1 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt2 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge6 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge8 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P01LogH2 = N3.frac (8386478865505167257298630375374324401415162834727665197235572677580277484128) (41931214649395599602652645553741617930108381358032208349409520907741357637265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P01LogH3 = N3.frac (250874853402554558777538840770748909904815742910935) (1756070177542309304119877344347929605327304100691757) := rfl
  have hInt19 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1756070177542309304119877344347929605327304100691757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8386242929879119920530529110748323586021676271606441669881904181548271527453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188090295099249137841 : Int) * (250874853402554558777538840770748909904815742910935 : Int) * (8386242929879119920530529110748323586021676271606441669881904181548271527453 : Int) = (47187125209467353620252925200163078697312624244705470733699206401191335 : Int) * 4775573913347815914084529 * 1756070177542309304119877344347929605327304100691757 := rfl
  have hBridge23 : ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH3) = N3.frac (47187125209467353620252925200163078697312624244705470733699206401191335) (8386242929879119920530529110748323586021676271606441669881904181548271527453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8386242929879119920530529110748323586021676271606441669881904181548271527453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41931214649395599602652645553741617930108381358032208349409520907741357637265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8386242929879119920530529110748323586021676271606441669881904181548271527453 + (47187125209467353620252925200163078697312624244705470733699206401191335 : Int) * 5) * (41931214649395599602652645553741617930108381358032208349409520907741357637265 : Int) = (8386478865505167257298630375374324401415162834727665197235572677580277484128 : Int) * 5 * 8386242929879119920530529110748323586021676271606441669881904181548271527453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH3)) = N3.frac (8386478865505167257298630375374324401415162834727665197235572677580277484128) (41931214649395599602652645553741617930108381358032208349409520907741357637265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41931214649395599602652645553741617930108381358032208349409520907741357637265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41931214649395599602652645553741617930108381358032208349409520907741357637265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8386478865505167257298630375374324401415162834727665197235572677580277484128 : Int) * 41931214649395599602652645553741617930108381358032208349409520907741357637265 = (8386478865505167257298630375374324401415162834727665197235572677580277484128 : Int) * 41931214649395599602652645553741617930108381358032208349409520907741357637265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH3)) = q11EdgeS003G030082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P01LogY ^ 2) 2 3 q11EdgeS003G030082P01LogH3 q11EdgeS003G030082P01LogH2 q11EdgeS003G030082P01LogH3_exact hBridge32
theorem q11EdgeS003G030082P01LogH1_exact : hsum (q11EdgeS003G030082P01LogY ^ 2) 1 5 = q11EdgeS003G030082P01LogH1 := by
  have hBridge1 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt2 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge6 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge8 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P01LogH1 = N3.frac (200250347080495379880466381761164190033318487449154423008649344012321945336370449738206051400615436129) (600736844503924231294125790120072012518131837136857361631018686471417347094364374128885026964791119555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P01LogH2 = N3.frac (8386478865505167257298630375374324401415162834727665197235572677580277484128) (41931214649395599602652645553741617930108381358032208349409520907741357637265) := rfl
  have hInt19 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41931214649395599602652645553741617930108381358032208349409520907741357637265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200245614834641410431375263373357337506043945712285787210339562157139115698121458042961675654930373185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188090295099249137841 : Int) * (8386478865505167257298630375374324401415162834727665197235572677580277484128 : Int) * (200245614834641410431375263373357337506043945712285787210339562157139115698121458042961675654930373185 : Int) = (1577415284656483030372795935617509091513912289545266103260618394276546082997231748125248561687648 : Int) * 4775573913347815914084529 * 41931214649395599602652645553741617930108381358032208349409520907741357637265 := rfl
  have hBridge23 : ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH2) = N3.frac (1577415284656483030372795935617509091513912289545266103260618394276546082997231748125248561687648) (200245614834641410431375263373357337506043945712285787210339562157139115698121458042961675654930373185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (200245614834641410431375263373357337506043945712285787210339562157139115698121458042961675654930373185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (600736844503924231294125790120072012518131837136857361631018686471417347094364374128885026964791119555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 200245614834641410431375263373357337506043945712285787210339562157139115698121458042961675654930373185 + (1577415284656483030372795935617509091513912289545266103260618394276546082997231748125248561687648 : Int) * 3) * (600736844503924231294125790120072012518131837136857361631018686471417347094364374128885026964791119555 : Int) = (200250347080495379880466381761164190033318487449154423008649344012321945336370449738206051400615436129 : Int) * 3 * 200245614834641410431375263373357337506043945712285787210339562157139115698121458042961675654930373185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH2)) = N3.frac (200250347080495379880466381761164190033318487449154423008649344012321945336370449738206051400615436129) (600736844503924231294125790120072012518131837136857361631018686471417347094364374128885026964791119555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (600736844503924231294125790120072012518131837136857361631018686471417347094364374128885026964791119555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (600736844503924231294125790120072012518131837136857361631018686471417347094364374128885026964791119555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200250347080495379880466381761164190033318487449154423008649344012321945336370449738206051400615436129 : Int) * 600736844503924231294125790120072012518131837136857361631018686471417347094364374128885026964791119555 = (200250347080495379880466381761164190033318487449154423008649344012321945336370449738206051400615436129 : Int) * 600736844503924231294125790120072012518131837136857361631018686471417347094364374128885026964791119555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH2)) = q11EdgeS003G030082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P01LogY ^ 2) 1 4 q11EdgeS003G030082P01LogH2 q11EdgeS003G030082P01LogH1 q11EdgeS003G030082P01LogH2_exact hBridge32
theorem q11EdgeS003G030082P01LogH0_exact : hsum (q11EdgeS003G030082P01LogY ^ 2) 0 6 = q11EdgeS003G030082P01LogH0 := by
  have hBridge1 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt2 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge6 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge8 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P01LogH0 = N3.frac (956300289515566639077080425141892792196573199955194725285789356503854776135323032457058387021809699657219579169000008755774028) (956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P01LogH1 = N3.frac (200250347080495379880466381761164190033318487449154423008649344012321945336370449738206051400615436129) (600736844503924231294125790120072012518131837136857361631018686471417347094364374128885026964791119555) := rfl
  have hInt19 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (600736844503924231294125790120072012518131837136857361631018686471417347094364374128885026964791119555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188090295099249137841 : Int) * (200250347080495379880466381761164190033318487449154423008649344012321945336370449738206051400615436129 : Int) * (956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 : Int) = (12555048958699146349318054787786686024527749056838399289248799491638126337468320291900182285144431774192426862533150819163 : Int) * 4775573913347815914084529 * 600736844503924231294125790120072012518131837136857361631018686471417347094364374128885026964791119555 := rfl
  have hBridge23 : ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH1) = N3.frac (12555048958699146349318054787786686024527749056838399289248799491638126337468320291900182285144431774192426862533150819163) (956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 + (12555048958699146349318054787786686024527749056838399289248799491638126337468320291900182285144431774192426862533150819163 : Int) * 1) * (956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 : Int) = (956300289515566639077080425141892792196573199955194725285789356503854776135323032457058387021809699657219579169000008755774028 : Int) * 1 * 956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH1)) = N3.frac (956300289515566639077080425141892792196573199955194725285789356503854776135323032457058387021809699657219579169000008755774028) (956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (956300289515566639077080425141892792196573199955194725285789356503854776135323032457058387021809699657219579169000008755774028 : Int) * 956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 = (956300289515566639077080425141892792196573199955194725285789356503854776135323032457058387021809699657219579169000008755774028 : Int) * 956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P01LogY ^ 2) * q11EdgeS003G030082P01LogH1)) = q11EdgeS003G030082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P01LogY ^ 2) 0 5 q11EdgeS003G030082P01LogH1 q11EdgeS003G030082P01LogH0 q11EdgeS003G030082P01LogH1_exact hBridge32
theorem q11EdgeS003G030082P01LogP0_exact : (q11EdgeS003G030082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P01LogP0 := by
  have hBridge1 : q11EdgeS003G030082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082P01LogP1_exact : (q11EdgeS003G030082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P01LogP1 := by
  have hBridge1 : q11EdgeS003G030082P01LogP1 = N3.frac (188090295099249137841) (4775573913347815914084529) := rfl
  have hBridge2 : q11EdgeS003G030082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt4 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge8 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge10 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (188090295099249137841 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 1 * 4775573913347815914084529 := rfl
  have hBridge15 : (q11EdgeS003G030082P01LogP0 * (q11EdgeS003G030082P01LogY ^ 2)) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188090295099249137841 : Int) * 4775573913347815914084529 = (188090295099249137841 : Int) * 4775573913347815914084529 := rfl
  have hBridge19 : (q11EdgeS003G030082P01LogP0 * (q11EdgeS003G030082P01LogY ^ 2)) = q11EdgeS003G030082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P01LogY ^ 2) 0 q11EdgeS003G030082P01LogP0 q11EdgeS003G030082P01LogP1 q11EdgeS003G030082P01LogP0_exact hBridge19
theorem q11EdgeS003G030082P01LogP2_exact : (q11EdgeS003G030082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P01LogP2 := by
  have hBridge1 : q11EdgeS003G030082P01LogP2 = N3.frac (35377959110522624239869097552181818141281) (22806106201848172780777627848674410458796157151841) := rfl
  have hBridge2 : q11EdgeS003G030082P01LogP1 = N3.frac (188090295099249137841) (4775573913347815914084529) := rfl
  have hBridge3 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt4 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge8 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge10 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge9.trans hBridge8
  have hInt11 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22806106201848172780777627848674410458796157151841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188090295099249137841 : Int) * (188090295099249137841 : Int) * (22806106201848172780777627848674410458796157151841 : Int) = (35377959110522624239869097552181818141281 : Int) * 4775573913347815914084529 * 4775573913347815914084529 := rfl
  have hBridge15 : (q11EdgeS003G030082P01LogP1 * (q11EdgeS003G030082P01LogY ^ 2)) = N3.frac (35377959110522624239869097552181818141281) (22806106201848172780777627848674410458796157151841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22806106201848172780777627848674410458796157151841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22806106201848172780777627848674410458796157151841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35377959110522624239869097552181818141281 : Int) * 22806106201848172780777627848674410458796157151841 = (35377959110522624239869097552181818141281 : Int) * 22806106201848172780777627848674410458796157151841 := rfl
  have hBridge19 : (q11EdgeS003G030082P01LogP1 * (q11EdgeS003G030082P01LogY ^ 2)) = q11EdgeS003G030082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P01LogY ^ 2) 1 q11EdgeS003G030082P01LogP1 q11EdgeS003G030082P01LogP2 q11EdgeS003G030082P01LogP1_exact hBridge19
theorem q11EdgeS003G030082P01LogP3_exact : (q11EdgeS003G030082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P01LogP3 := by
  have hBridge1 : q11EdgeS003G030082P01LogP3 = N3.frac (6654250769107369937744651006705471978582663926892992381314321) (108912245842585972993902975464263942675606185345538203504959794565561967889) := rfl
  have hBridge2 : q11EdgeS003G030082P01LogP2 = N3.frac (35377959110522624239869097552181818141281) (22806106201848172780777627848674410458796157151841) := rfl
  have hBridge3 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt4 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge8 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge10 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge9.trans hBridge8
  have hInt11 : (22806106201848172780777627848674410458796157151841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108912245842585972993902975464263942675606185345538203504959794565561967889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35377959110522624239869097552181818141281 : Int) * (188090295099249137841 : Int) * (108912245842585972993902975464263942675606185345538203504959794565561967889 : Int) = (6654250769107369937744651006705471978582663926892992381314321 : Int) * 22806106201848172780777627848674410458796157151841 * 4775573913347815914084529 := rfl
  have hBridge15 : (q11EdgeS003G030082P01LogP2 * (q11EdgeS003G030082P01LogY ^ 2)) = N3.frac (6654250769107369937744651006705471978582663926892992381314321) (108912245842585972993902975464263942675606185345538203504959794565561967889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108912245842585972993902975464263942675606185345538203504959794565561967889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108912245842585972993902975464263942675606185345538203504959794565561967889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6654250769107369937744651006705471978582663926892992381314321 : Int) * 108912245842585972993902975464263942675606185345538203504959794565561967889 = (6654250769107369937744651006705471978582663926892992381314321 : Int) * 108912245842585972993902975464263942675606185345538203504959794565561967889 := rfl
  have hBridge19 : (q11EdgeS003G030082P01LogP2 * (q11EdgeS003G030082P01LogY ^ 2)) = q11EdgeS003G030082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P01LogY ^ 2) 2 q11EdgeS003G030082P01LogP2 q11EdgeS003G030082P01LogP3 q11EdgeS003G030082P01LogP2_exact hBridge19
theorem q11EdgeS003G030082P01LogP4_exact : (q11EdgeS003G030082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P01LogP4 := by
  have hBridge1 : q11EdgeS003G030082P01LogP4 = N3.frac (1251599990825810750076240666003477658990797743586475182327344072324722877676320961) (520118480089977689432143541229499577937776482369573473273609252356205495319795994916783573129689281) := rfl
  have hBridge2 : q11EdgeS003G030082P01LogP3 = N3.frac (6654250769107369937744651006705471978582663926892992381314321) (108912245842585972993902975464263942675606185345538203504959794565561967889) := rfl
  have hBridge3 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt4 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge8 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge10 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge9.trans hBridge8
  have hInt11 : (108912245842585972993902975464263942675606185345538203504959794565561967889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (520118480089977689432143541229499577937776482369573473273609252356205495319795994916783573129689281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6654250769107369937744651006705471978582663926892992381314321 : Int) * (188090295099249137841 : Int) * (520118480089977689432143541229499577937776482369573473273609252356205495319795994916783573129689281 : Int) = (1251599990825810750076240666003477658990797743586475182327344072324722877676320961 : Int) * 108912245842585972993902975464263942675606185345538203504959794565561967889 * 4775573913347815914084529 := rfl
  have hBridge15 : (q11EdgeS003G030082P01LogP3 * (q11EdgeS003G030082P01LogY ^ 2)) = N3.frac (1251599990825810750076240666003477658990797743586475182327344072324722877676320961) (520118480089977689432143541229499577937776482369573473273609252356205495319795994916783573129689281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520118480089977689432143541229499577937776482369573473273609252356205495319795994916783573129689281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (520118480089977689432143541229499577937776482369573473273609252356205495319795994916783573129689281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1251599990825810750076240666003477658990797743586475182327344072324722877676320961 : Int) * 520118480089977689432143541229499577937776482369573473273609252356205495319795994916783573129689281 = (1251599990825810750076240666003477658990797743586475182327344072324722877676320961 : Int) * 520118480089977689432143541229499577937776482369573473273609252356205495319795994916783573129689281 := rfl
  have hBridge19 : (q11EdgeS003G030082P01LogP3 * (q11EdgeS003G030082P01LogY ^ 2)) = q11EdgeS003G030082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P01LogY ^ 2) 3 q11EdgeS003G030082P01LogP3 q11EdgeS003G030082P01LogP4 q11EdgeS003G030082P01LogP3_exact hBridge19
theorem q11EdgeS003G030082P01LogP5_exact : (q11EdgeS003G030082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P01LogP5 := by
  have hBridge1 : q11EdgeS003G030082P01LogP5 = N3.frac (235413811620644257607276605914486995024757346639056153257894782204190640872978818267796855840046585201) (2483864245367812830988911966460013001326100447288669836068831448582761397425936530225367498284479364221936069460097339233649) := rfl
  have hBridge2 : q11EdgeS003G030082P01LogP4 = N3.frac (1251599990825810750076240666003477658990797743586475182327344072324722877676320961) (520118480089977689432143541229499577937776482369573473273609252356205495319795994916783573129689281) := rfl
  have hBridge3 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt4 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge8 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge10 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge9.trans hBridge8
  have hInt11 : (520118480089977689432143541229499577937776482369573473273609252356205495319795994916783573129689281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2483864245367812830988911966460013001326100447288669836068831448582761397425936530225367498284479364221936069460097339233649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1251599990825810750076240666003477658990797743586475182327344072324722877676320961 : Int) * (188090295099249137841 : Int) * (2483864245367812830988911966460013001326100447288669836068831448582761397425936530225367498284479364221936069460097339233649 : Int) = (235413811620644257607276605914486995024757346639056153257894782204190640872978818267796855840046585201 : Int) * 520118480089977689432143541229499577937776482369573473273609252356205495319795994916783573129689281 * 4775573913347815914084529 := rfl
  have hBridge15 : (q11EdgeS003G030082P01LogP4 * (q11EdgeS003G030082P01LogY ^ 2)) = N3.frac (235413811620644257607276605914486995024757346639056153257894782204190640872978818267796855840046585201) (2483864245367812830988911966460013001326100447288669836068831448582761397425936530225367498284479364221936069460097339233649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2483864245367812830988911966460013001326100447288669836068831448582761397425936530225367498284479364221936069460097339233649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2483864245367812830988911966460013001326100447288669836068831448582761397425936530225367498284479364221936069460097339233649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235413811620644257607276605914486995024757346639056153257894782204190640872978818267796855840046585201 : Int) * 2483864245367812830988911966460013001326100447288669836068831448582761397425936530225367498284479364221936069460097339233649 = (235413811620644257607276605914486995024757346639056153257894782204190640872978818267796855840046585201 : Int) * 2483864245367812830988911966460013001326100447288669836068831448582761397425936530225367498284479364221936069460097339233649 := rfl
  have hBridge19 : (q11EdgeS003G030082P01LogP4 * (q11EdgeS003G030082P01LogY ^ 2)) = q11EdgeS003G030082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P01LogY ^ 2) 4 q11EdgeS003G030082P01LogP4 q11EdgeS003G030082P01LogP5 q11EdgeS003G030082P01LogP4_exact hBridge19
theorem q11EdgeS003G030082P01LogP6_exact : (q11EdgeS003G030082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P01LogP6 := by
  have hBridge1 : q11EdgeS003G030082P01LogP6 = N3.frac (44279053298166024342621180477544312372891697260771353491999742892578988338496034180585702921560694020853913677475399691041) (11861877294475885558501810626068000837044248208210422527718909403831210900824547256944872635374773715930233147010877196712072852788449254478267116321) := rfl
  have hBridge2 : q11EdgeS003G030082P01LogP5 = N3.frac (235413811620644257607276605914486995024757346639056153257894782204190640872978818267796855840046585201) (2483864245367812830988911966460013001326100447288669836068831448582761397425936530225367498284479364221936069460097339233649) := rfl
  have hBridge3 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hInt4 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge8 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge10 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge9.trans hBridge8
  have hInt11 : (2483864245367812830988911966460013001326100447288669836068831448582761397425936530225367498284479364221936069460097339233649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11861877294475885558501810626068000837044248208210422527718909403831210900824547256944872635374773715930233147010877196712072852788449254478267116321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (235413811620644257607276605914486995024757346639056153257894782204190640872978818267796855840046585201 : Int) * (188090295099249137841 : Int) * (11861877294475885558501810626068000837044248208210422527718909403831210900824547256944872635374773715930233147010877196712072852788449254478267116321 : Int) = (44279053298166024342621180477544312372891697260771353491999742892578988338496034180585702921560694020853913677475399691041 : Int) * 2483864245367812830988911966460013001326100447288669836068831448582761397425936530225367498284479364221936069460097339233649 * 4775573913347815914084529 := rfl
  have hBridge15 : (q11EdgeS003G030082P01LogP5 * (q11EdgeS003G030082P01LogY ^ 2)) = N3.frac (44279053298166024342621180477544312372891697260771353491999742892578988338496034180585702921560694020853913677475399691041) (11861877294475885558501810626068000837044248208210422527718909403831210900824547256944872635374773715930233147010877196712072852788449254478267116321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11861877294475885558501810626068000837044248208210422527718909403831210900824547256944872635374773715930233147010877196712072852788449254478267116321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11861877294475885558501810626068000837044248208210422527718909403831210900824547256944872635374773715930233147010877196712072852788449254478267116321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44279053298166024342621180477544312372891697260771353491999742892578988338496034180585702921560694020853913677475399691041 : Int) * 11861877294475885558501810626068000837044248208210422527718909403831210900824547256944872635374773715930233147010877196712072852788449254478267116321 = (44279053298166024342621180477544312372891697260771353491999742892578988338496034180585702921560694020853913677475399691041 : Int) * 11861877294475885558501810626068000837044248208210422527718909403831210900824547256944872635374773715930233147010877196712072852788449254478267116321 := rfl
  have hBridge19 : (q11EdgeS003G030082P01LogP5 * (q11EdgeS003G030082P01LogY ^ 2)) = q11EdgeS003G030082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P01LogY ^ 2) 5 q11EdgeS003G030082P01LogP5 q11EdgeS003G030082P01LogP6 q11EdgeS003G030082P01LogP5_exact hBridge19
def q11EdgeS003G030082P01LogPositive : QI := ⟨((1510445916497 : Rat) / 1099511627776), ((1510445916499 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G030082P01LogPositive_exact : logPos q11EdgeS003G030082P01LogArgument q11EdgeS003G030082P01LogK = q11EdgeS003G030082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082P01LogArgument q11EdgeS003G030082P01LogK q11EdgeS003G030082P01LogDown q11EdgeS003G030082P01LogUp q11EdgeS003G030082P01LogY q11EdgeS003G030082P01LogH0 q11EdgeS003G030082P01LogP6 q11EdgeS003G030082P01LogPositive
    q11EdgeS003G030082P01LogDown_exact q11EdgeS003G030082P01LogUp_exact q11EdgeS003G030082P01LogY_exact q11EdgeS003G030082P01LogH0_exact q11EdgeS003G030082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P01LogDown = N3.frac (1085797026247) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082P01LogUp = N3.frac (135724628281) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G030082P01LogY = N3.frac (-13714601529) (2185308654023) := rfl
  have hBridge7 : q11EdgeS003G030082P01LogH0 = N3.frac (956300289515566639077080425141892792196573199955194725285789356503854776135323032457058387021809699657219579169000008755774028) (956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865) := rfl
  have hBridge8 : q11EdgeS003G030082P01LogP6 = N3.frac (44279053298166024342621180477544312372891697260771353491999742892578988338496034180585702921560694020853913677475399691041) (11861877294475885558501810626068000837044248208210422527718909403831210900824547256944872635374773715930233147010877196712072852788449254478267116321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1085797026247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085797026246 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185308654023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185308654022 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13714601529 : Int) * 1 < (0 : Int) * 2185308654023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13714601528 rfl
  have hBridge16 : q11EdgeS003G030082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G030082P01LogY) = N3.frac (13714601529) (2185308654023) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13714601529) (2185308654023))
  have hInt18 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13714601529 : Int) * (956300289515566639077080425141892792196573199955194725285789356503854776135323032457058387021809699657219579169000008755774028 : Int) * (2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895 : Int) = (-13115277412773332897587918347506972929813202076665936310897221670679692807179453971844489581491585063265934416359904069482951871987288812 : Int) * 2185308654023 * 956287734466607939930731107087105005510548672206137886886500107704363138008985564136766486839524555225445386742137475604954865 := rfl
  have hBridge22 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogH0) = N3.frac (-13115277412773332897587918347506972929813202076665936310897221670679692807179453971844489581491585063265934416359904069482951871987288812) (2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13115277412773332897587918347506972929813202076665936310897221670679692807179453971844489581491585063265934416359904069482951871987288812 : Int) * (2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895 : Int) = (-26230554825546665795175836695013945859626404153331872621794443341359385614358907943688979162983170126531868832719808138965903743974577624 : Int) * 1 * 2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogH0)) = N3.frac (-26230554825546665795175836695013945859626404153331872621794443341359385614358907943688979162983170126531868832719808138965903743974577624) (2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11861877294475885558501810626068000837044248208210422527718909403831210900824547256944872635374773715930233147010877196712072852788449254478267116321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25921863104577082283080575403661101866071603409578247911609527317771860853159136706952556357922011605327695951866919532487403327001443862665339717072906085609383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13714601529 : Int) * (44279053298166024342621180477544312372891697260771353491999742892578988338496034180585702921560694020853913677475399691041 : Int) * (25921863104577082283080575403661101866071603409578247911609527317771860853159136706952556357922011605327695951866919532487403327001443862665339717072906085609383 : Int) = (607269572065700250345163661645114176634514089403979916320779163142170676220410879933496943403576061284704242406738129462637026201689 : Int) * 2185308654023 * 11861877294475885558501810626068000837044248208210422527718909403831210900824547256944872635374773715930233147010877196712072852788449254478267116321 := rfl
  have hBridge32 : ((-q11EdgeS003G030082P01LogY) * q11EdgeS003G030082P01LogP6) = N3.frac (607269572065700250345163661645114176634514089403979916320779163142170676220410879933496943403576061284704242406738129462637026201689) (25921863104577082283080575403661101866071603409578247911609527317771860853159136706952556357922011605327695951866919532487403327001443862665339717072906085609383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185308654023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13714601529 : Int) * (-13714601529 : Int) * (4775573913347815914084529 : Int) = (188090295099249137841 : Int) * 2185308654023 * 2185308654023 := rfl
  have hBridge37 : (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) = N3.frac (188090295099249137841) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G030082P01LogY ^ 2) = (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogY) := pow_two q11EdgeS003G030082P01LogY
  have hBridge39 : (q11EdgeS003G030082P01LogY ^ 2) = N3.frac (188090295099249137841) (4775573913347815914084529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4775573913347815914084529 - (188090295099249137841 : Int) * 1) * (4775573913347815914084529 : Int) = (4775385823052716664946688 : Int) * 1 * 4775573913347815914084529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G030082P01LogY ^ 2)) = N3.frac (4775385823052716664946688) (4775573913347815914084529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25921863104577082283080575403661101866071603409578247911609527317771860853159136706952556357922011605327695951866919532487403327001443862665339717072906085609383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4775573913347815914084529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25920842148568583553961671800095999812731280503471446212683802132882285234877250700839430563736883139046403264103282064217567959932623817741452401884971743051776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4775385823052716664946688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (607269572065700250345163661645114176634514089403979916320779163142170676220410879933496943403576061284704242406738129462637026201689 : Int) * 4775573913347815914084529 * (25920842148568583553961671800095999812731280503471446212683802132882285234877250700839430563736883139046403264103282064217567959932623817741452401884971743051776 : Int) = (607269572065700250345163661645114176634514089403979916320779163142170676220410879933496943403576061284704242406738129462637026201689 : Int) * 25921863104577082283080575403661101866071603409578247911609527317771860853159136706952556357922011605327695951866919532487403327001443862665339717072906085609383 * (4775385823052716664946688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G030082P01LogY) * q11EdgeS003G030082P01LogP6) / ((1 : Rat) - (q11EdgeS003G030082P01LogY ^ 2))) = N3.frac (607269572065700250345163661645114176634514089403979916320779163142170676220410879933496943403576061284704242406738129462637026201689) (25920842148568583553961671800095999812731280503471446212683802132882285234877250700839430563736883139046403264103282064217567959932623817741452401884971743051776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25920842148568583553961671800095999812731280503471446212683802132882285234877250700839430563736883139046403264103282064217567959932623817741452401884971743051776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12960421074284291776980835900047999906365640251735723106341901066441142617438625350419715281868441569523201632051641032108783979966311908870726200942485871525888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (607269572065700250345163661645114176634514089403979916320779163142170676220410879933496943403576061284704242406738129462637026201689 : Int) * (12960421074284291776980835900047999906365640251735723106341901066441142617438625350419715281868441569523201632051641032108783979966311908870726200942485871525888 : Int) = (607269572065700250345163661645114176634514089403979916320779163142170676220410879933496943403576061284704242406738129462637026201689 : Int) * 1 * 25920842148568583553961671800095999812731280503471446212683802132882285234877250700839430563736883139046403264103282064217567959932623817741452401884971743051776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G030082P01LogY) * q11EdgeS003G030082P01LogP6) / ((1 : Rat) - (q11EdgeS003G030082P01LogY ^ 2)))) = N3.frac (607269572065700250345163661645114176634514089403979916320779163142170676220410879933496943403576061284704242406738129462637026201689) (12960421074284291776980835900047999906365640251735723106341901066441142617438625350419715281868441569523201632051641032108783979966311908870726200942485871525888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G030082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G030082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G030082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G030082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((135724628281 : Int) * 1099511627776 - (1085797026247 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G030082P01LogUp - q11EdgeS003G030082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085797026247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1085797026247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1085797026247 : Int) = (1 : Int) * 1099511627776 * (1085797026247 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G030082P01LogUp - q11EdgeS003G030082P01LogDown) / q11EdgeS003G030082P01LogDown) = N3.frac (1) (1085797026247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12960421074284291776980835900047999906365640251735723106341901066441142617438625350419715281868441569523201632051641032108783979966311908870726200942485871525888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-26230554825546665795175836695013945859626404153331872621794443341359385614358907943688979162983170126531868832719808138965903743974577624 : Int) * 12960421074284291776980835900047999906365640251735723106341901066441142617438625350419715281868441569523201632051641032108783979966311908870726200942485871525888 - (607269572065700250345163661645114176634514089403979916320779163142170676220410879933496943403576061284704242406738129462637026201689 : Int) * 2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895) * (4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880 : Int) = (-62630509822361286716652893248431020844106007192195420445067171832841794513569513903838907604842123188993398726659903057072060990948633446919893777476320726504921 : Int) * 2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895 * 12960421074284291776980835900047999906365640251735723106341901066441142617438625350419715281868441569523201632051641032108783979966311908870726200942485871525888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P01LogY) * q11EdgeS003G030082P01LogP6) / ((1 : Rat) - (q11EdgeS003G030082P01LogY ^ 2))))) = N3.frac (-62630509822361286716652893248431020844106007192195420445067171832841794513569513903838907604842123188993398726659903057072060990948633446919893777476320726504921) (4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G030082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (475860797271676286138307745124671932597233915035081233591235343034728995105158878317984617568907738138812315782535724388302024105742462626955946670804697088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62630509822361286716652893248431020844106007192195420445067171832841794513569513903838907604842123188993398726659903057072060990948633446919893777476320726504921 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880) * (475860797271676286138307745124671932597233915035081233591235343034728995105158878317984617568907738138812315782535724388302024105742462626955946670804697088000000000000000000000 : Int) = (653710229071638733331728571263926642835163560965556730899350676964903906224840992006764327547183850509657512889124886708973594114783964941414631328246281319212002092589071739767 : Int) * 4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P01LogY) * q11EdgeS003G030082P01LogP6) / ((1 : Rat) - (q11EdgeS003G030082P01LogY ^ 2))))) + ((q11EdgeS003G030082P01LogK : Rat) * L2.lo)) = N3.frac (653710229071638733331728571263926642835163560965556730899350676964903906224840992006764327547183850509657512889124886708973594114783964941414631328246281319212002092589071739767) (475860797271676286138307745124671932597233915035081233591235343034728995105158878317984617568907738138812315782535724388302024105742462626955946670804697088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12960421074284291776980835900047999906365640251735723106341901066441142617438625350419715281868441569523201632051641032108783979966311908870726200942485871525888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-26230554825546665795175836695013945859626404153331872621794443341359385614358907943688979162983170126531868832719808138965903743974577624 : Int) * 12960421074284291776980835900047999906365640251735723106341901066441142617438625350419715281868441569523201632051641032108783979966311908870726200942485871525888 + (607269572065700250345163661645114176634514089403979916320779163142170676220410879933496943403576061284704242406738129462637026201689 : Int) * 2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895) * (4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880 : Int) = (-62630509822361286716652892780833450353516814426419400978329255824265945672504978336838951985370702499277021177867256636318493801726366793731534091245810551204391 : Int) * 2089783861865927023048470831482858115811923116787025015591082972536666341526832835243354511242735748976975789422155135792290913702815671895 * 12960421074284291776980835900047999906365640251735723106341901066441142617438625350419715281868441569523201632051641032108783979966311908870726200942485871525888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P01LogY) * q11EdgeS003G030082P01LogP6) / ((1 : Rat) - (q11EdgeS003G030082P01LogY ^ 2))))) = N3.frac (-62630509822361286716652892780833450353516814426419400978329255824265945672504978336838951985370702499277021177867256636318493801726366793731534091245810551204391) (4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085797026247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62630509822361286716652892780833450353516814426419400978329255824265945672504978336838951985370702499277021177867256636318493801726366793731534091245810551204391 : Int) * 1085797026247 + (1 : Int) * 4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880) * (4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880 : Int) = (-62630509817765803405332450873266950286174067396904961158314325372247978836656044910805434553650170619790754625841054282371901010140406589816499685406301382093351 : Int) * 4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880 * 1085797026247 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P01LogY) * q11EdgeS003G030082P01LogP6) / ((1 : Rat) - (q11EdgeS003G030082P01LogY ^ 2))))) + ((q11EdgeS003G030082P01LogUp - q11EdgeS003G030082P01LogDown) / q11EdgeS003G030082P01LogDown)) = N3.frac (-62630509817765803405332450873266950286174067396904961158314325372247978836656044910805434553650170619790754625841054282371901010140406589816499685406301382093351) (4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G030082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (475860797271676286138307745124671932597233915035081233591235343034728995105158878317984617568907738138812315782535724388302024105742462626955946670804697088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62630509817765803405332450873266950286174067396904961158314325372247978836656044910805434553650170619790754625841054282371901010140406589816499685406301382093351 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880) * (475860797271676286138307745124671932597233915035081233591235343034728995105158878317984617568907738138812315782535724388302024105742462626955946670804697088000000000000000000000 : Int) = (653710229072076992773228278161887589416642364928104740696890806574434385891436139408020235832956144944112032625210544666358945795300016276923660502730923301695105766021013165193 : Int) * 4989762113599452334137621821518479963950771496918253395941631910579839907713870759911590383519350004266432628339881797361881832287030084915229587362857060537466880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P01LogY) * q11EdgeS003G030082P01LogP6) / ((1 : Rat) - (q11EdgeS003G030082P01LogY ^ 2))))) + ((q11EdgeS003G030082P01LogUp - q11EdgeS003G030082P01LogDown) / q11EdgeS003G030082P01LogDown)) + ((q11EdgeS003G030082P01LogK : Rat) * L2.hi)) = N3.frac (653710229072076992773228278161887589416642364928104740696890806574434385891436139408020235832956144944112032625210544666358945795300016276923660502730923301695105766021013165193) (475860797271676286138307745124671932597233915035081233591235343034728995105158878317984617568907738138812315782535724388302024105742462626955946670804697088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (475860797271676286138307745124671932597233915035081233591235343034728995105158878317984617568907738138812315782535724388302024105742462626955946670804697088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1510445916497 : Int) * 475860797271676286138307745124671932597233915035081233591235343034728995105158878317984617568907738138812315782535724388302024105742462626955946670804697088000000000000000000000 ≤ (653710229071638733331728571263926642835163560965556730899350676964903906224840992006764327547183850509657512889124886708973594114783964941414631328246281319212002092589071739767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369135885702210192738220014864464206185193682659448874619618845064249314323273102397256334299329885766254823202498545308890276095872681435137095128982021722528534860054440968192 rfl
  have hInt115 : (653710229071638733331728571263926642835163560965556730899350676964903906224840992006764327547183850509657512889124886708973594114783964941414631328246281319212002092589071739767 : Int) * 1099511627776 < ((1510445916497 : Int)+1) * 475860797271676286138307745124671932597233915035081233591235343034728995105158878317984617568907738138812315782535724388302024105742462626955946670804697088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106724911569466093400087730260207726412040232375632358971616497970479680781885775920728283269577852372557492580037179079411748009869781191818851541822675365471465139945559031807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P01LogY) * q11EdgeS003G030082P01LogP6) / ((1 : Rat) - (q11EdgeS003G030082P01LogY ^ 2))))) + ((q11EdgeS003G030082P01LogK : Rat) * L2.lo))) = N3.frac (1510445916497) 1099511627776 := root129_rdn_cert (1510445916497 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (475860797271676286138307745124671932597233915035081233591235343034728995105158878317984617568907738138812315782535724388302024105742462626955946670804697088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1510445916499 : Int)-1) * 475860797271676286138307745124671932597233915035081233591235343034728995105158878317984617568907738138812315782535724388302024105742462626955946670804697088000000000000000000000 < (653710229072076992773228278161887589416642364928104740696890806574434385891436139408020235832956144944112032625210544666358945795300016276923660502730923301695105766021013165193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375146440342077284603848180819334631690720960666911748685256483333620609955654170106132951639856481291302214712698088063008959591641595991263380530762323026247575882081415200767 rfl
  have hInt119 : (653710229072076992773228278161887589416642364928104740696890806574434385891436139408020235832956144944112032625210544666358945795300016276923660502730923301695105766021013165193 : Int) * 1099511627776 ≤ (1510445916499 : Int) * 475860797271676286138307745124671932597233915035081233591235343034728995105158878317984617568907738138812315782535724388302024105742462626955946670804697088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100714356929599001534459564305337300906512954368169484905978859701108385149504708211851665929051256847510101069837636325293064514100866635692566140042374061752424117918584799232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P01LogY) * q11EdgeS003G030082P01LogP6) / ((1 : Rat) - (q11EdgeS003G030082P01LogY ^ 2))))) + ((q11EdgeS003G030082P01LogUp - q11EdgeS003G030082P01LogDown) / q11EdgeS003G030082P01LogDown)) + ((q11EdgeS003G030082P01LogK : Rat) * L2.hi))) = N3.frac (1510445916499) 1099511627776 := root129_rup_cert (1510445916499 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G030082P01LogPositive.lo = N3.frac (1510445916497) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G030082P01LogPositive.hi = N3.frac (1510445916499) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1510445916497 : Int) * 1099511627776 = (1510445916497 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P01LogY) * q11EdgeS003G030082P01LogP6) / ((1 : Rat) - (q11EdgeS003G030082P01LogY ^ 2))))) + ((q11EdgeS003G030082P01LogK : Rat) * L2.lo))) = q11EdgeS003G030082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1510445916499 : Int) * 1099511627776 = (1510445916499 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G030082P01LogY * q11EdgeS003G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P01LogY) * q11EdgeS003G030082P01LogP6) / ((1 : Rat) - (q11EdgeS003G030082P01LogY ^ 2))))) + ((q11EdgeS003G030082P01LogUp - q11EdgeS003G030082P01LogDown) / q11EdgeS003G030082P01LogDown)) + ((q11EdgeS003G030082P01LogK : Rat) * L2.hi))) = q11EdgeS003G030082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G030082P01LogValue : QI := ⟨((1510445916497 : Rat) / 1099511627776), ((1510445916499 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G030082P01LogValue_exact : logI q11EdgeS003G030082P01LogArgument = q11EdgeS003G030082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082P01LogArgument q11EdgeS003G030082P01LogK q11EdgeS003G030082P01LogPositive q11EdgeS003G030082P01LogValue q11EdgeS003G030082P01LogK_exact q11EdgeS003G030082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P01LogArgument = N3.frac (98684563701951601568355987651221809) (24982759818216795727778758506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24982759818216795727778758506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24982759818216795727778758506249999 rfl
  have hInt7 : (0 : Int) * 24982759818216795727778758506250000 < (98684563701951601568355987651221809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98684563701951601568355987651221808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P01LogPositive.lo = N3.frac (1510445916497) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G030082P01LogPositive.hi = N3.frac (1510445916499) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G030082P01LogValue.lo = N3.frac (1510445916497) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G030082P01LogValue.hi = N3.frac (1510445916499) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1510445916497 : Int) * 1099511627776 = (1510445916497 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G030082P01LogPositive.lo = q11EdgeS003G030082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1510445916499 : Int) * 1099511627776 = (1510445916499 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G030082P01LogPositive.hi = q11EdgeS003G030082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082P01AtanMagnitude : Rat := ((43870489676354329 : Rat) / 9452556445312500)
def q11EdgeS003G030082P01AtanReduced : Rat := ((9452556445312500 : Rat) / 43870489676354329)
def q11EdgeS003G030082P01AtanRatio : Rat := ((-6060263895104329 : Rat) / 184934515150729816)
def q11EdgeS003G030082P01AtanDown : Rat := ((-36030757237 : Rat) / 1099511627776)
def q11EdgeS003G030082P01AtanUp : Rat := ((-9007689309 : Rat) / 274877906944)
def q11EdgeS003G030082P01AtanIndex : Nat := 1
theorem q11EdgeS003G030082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082P01AtanArgument = q11EdgeS003G030082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082P01AtanArgument = N3.frac (43870489676354329) (9452556445312500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9452556445312500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9452556445312499 rfl
  have hInt5 : (0 : Int) * 9452556445312500 ≤ (43870489676354329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43870489676354329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082P01AtanMagnitude = N3.frac (43870489676354329) (9452556445312500) := rfl
  have hInt8 : (9452556445312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9452556445312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43870489676354329 : Int) * 9452556445312500 = (43870489676354329 : Int) * 9452556445312500 := rfl
  have hBridge11 : q11EdgeS003G030082P01AtanArgument = q11EdgeS003G030082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082P01AtanMagnitude = q11EdgeS003G030082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G030082P01AtanMagnitude = N3.frac (43870489676354329) (9452556445312500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9452556445312500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9452556445312499 rfl
  have hInt5 : (1 : Int) * 9452556445312500 < (43870489676354329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34417933231041828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9452556445312500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43870489676354329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43870489676354329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9452556445312500 * (43870489676354329 : Int) = (9452556445312500 : Int) * 1 * (43870489676354329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082P01AtanMagnitude) = N3.frac (9452556445312500) (43870489676354329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082P01AtanReduced = N3.frac (9452556445312500) (43870489676354329) := rfl
  have hInt14 : (43870489676354329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (43870489676354329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9452556445312500 : Int) * 43870489676354329 = (9452556445312500 : Int) * 43870489676354329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082P01AtanMagnitude) = q11EdgeS003G030082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082P01AtanIndex_exact : atIdx q11EdgeS003G030082P01AtanReduced = q11EdgeS003G030082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G030082P01AtanReduced = N3.frac (9452556445312500) (43870489676354329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (43870489676354329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43870489676354328 rfl
  have hInt12 : (1 : Int) * 43870489676354329 ≤ (9452556445312500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31749961886145671 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (43870489676354329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43870489676354328 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (9452556445312500 : Int) * 8 < (3 : Int) * 43870489676354329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55991017466562986 rfl
  have hBridge25 : q11EdgeS003G030082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G030082P01AtanIndex]
theorem q11EdgeS003G030082P01AtanRatio_exact : (q11EdgeS003G030082P01AtanReduced - (q11EdgeS003G030082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082P01AtanReduced * ((q11EdgeS003G030082P01AtanIndex : Rat) / 4)) = q11EdgeS003G030082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G030082P01AtanReduced = N3.frac (9452556445312500) (43870489676354329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G030082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G030082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (43870489676354329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175481958705417316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9452556445312500 : Int) * 4 - (1 : Int) * 43870489676354329) * (175481958705417316 : Int) = (-6060263895104329 : Int) * 43870489676354329 * 4 := rfl
  have hBridge16 : (q11EdgeS003G030082P01AtanReduced - ((q11EdgeS003G030082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6060263895104329) (175481958705417316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (43870489676354329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43870489676354329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9452556445312500 : Int) * (1 : Int) * (43870489676354329 : Int) = (2363139111328125 : Int) * 43870489676354329 * 4 := rfl
  have hBridge22 : (q11EdgeS003G030082P01AtanReduced * ((q11EdgeS003G030082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2363139111328125) (43870489676354329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (43870489676354329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43870489676354329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 43870489676354329 + (2363139111328125 : Int) * 1) * (43870489676354329 : Int) = (46233628787682454 : Int) * 1 * 43870489676354329 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082P01AtanReduced * ((q11EdgeS003G030082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (46233628787682454) (43870489676354329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (175481958705417316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (43870489676354329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184934515150729816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46233628787682454 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6060263895104329 : Int) * 43870489676354329 * (184934515150729816 : Int) = (-6060263895104329 : Int) * 175481958705417316 * (46233628787682454 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P01AtanReduced - ((q11EdgeS003G030082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P01AtanReduced * ((q11EdgeS003G030082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6060263895104329) (184934515150729816) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082P01AtanRatio = N3.frac (-6060263895104329) (184934515150729816) := rfl
  have hInt35 : (184934515150729816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (184934515150729816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6060263895104329 : Int) * 184934515150729816 = (-6060263895104329 : Int) * 184934515150729816 := rfl
  have hBridge38 : ((q11EdgeS003G030082P01AtanReduced - ((q11EdgeS003G030082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P01AtanReduced * ((q11EdgeS003G030082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082P01AtanDown_exact : rdn q11EdgeS003G030082P01AtanRatio = q11EdgeS003G030082P01AtanDown := by
  have hBridge1 : q11EdgeS003G030082P01AtanRatio = N3.frac (-6060263895104329) (184934515150729816) := rfl
  have hInt2 : 0 < (184934515150729816 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-36030757237 : Int) * 184934515150729816 ≤ (-6060263895104329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79961567539436088 rfl
  have hInt4 : (-6060263895104329 : Int) * 1099511627776 < ((-36030757237 : Int)+1) * 184934515150729816 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104972947611293727 rfl
  have hBridge5 : (rdn q11EdgeS003G030082P01AtanRatio) = N3.frac (-36030757237) 1099511627776 := root129_rdn_cert (-36030757237 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-36030757237 : Int) * 1099511627776 = (-36030757237 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082P01AtanRatio) = q11EdgeS003G030082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082P01AtanUp_exact : rup q11EdgeS003G030082P01AtanRatio = q11EdgeS003G030082P01AtanUp := by
  have hBridge1 : q11EdgeS003G030082P01AtanRatio = N3.frac (-6060263895104329) (184934515150729816) := rfl
  have hInt2 : 0 < (184934515150729816 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-36030757236 : Int)-1) * 184934515150729816 < (-6060263895104329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79961567539436087 rfl
  have hInt4 : (-6060263895104329 : Int) * 1099511627776 ≤ (-36030757236 : Int) * 184934515150729816 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104972947611293728 rfl
  have hBridge5 : (rup q11EdgeS003G030082P01AtanRatio) = N3.frac (-36030757236) 1099511627776 := root129_rup_cert (-36030757236 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P01AtanUp = N3.frac (-9007689309) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-36030757236 : Int) * 274877906944 = (-9007689309 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082P01AtanRatio) = q11EdgeS003G030082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082P01AtanH0 : Rat := ((8944295107615038121641437607490360426072895243051703170232920557881501844760040655993925801517548689330747314490243158178813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G030082P01AtanH1 : Rat := ((2465476677242164349531831241158856673314815330281534993230237464119582710524073793859013765992277083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G030082P01AtanH2 : Rat := ((1223486614336539782698241388308807457652191038105846356205058114729401616013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G030082P01AtanH3 : Rat := ((144567920916440943734711463059363813339563672593679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G030082P01AtanH4 : Rat := ((13286500076557276270900415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G030082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P01AtanP1 : Rat := ((1298215467071627874169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G030082P01AtanP2 : Rat := ((1685363398944004917234181696203970097440561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G030082P01AtanP3 : Rat := ((2187964832145517647946068870788856393344214358454698172264768809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G030082P01AtanP4 : Rat := ((2840449786500089074968163734289767723456367060619241941222309468992823949002927994721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G030082P01AtanP5 : Rat := ((3687515846274718813892183987612565958069131050805196735489818495093079839304215552017247949125443284261849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G030082P01AtanP6 : Rat := ((4787190106705563216303886829735695814120328914573057855101035569253454147797783214603087430399823905077640614979936818219278481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G030082P01AtanH6_exact : hsum (-q11EdgeS003G030082P01AtanDown ^ 2) 6 0 = q11EdgeS003G030082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge8 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (-1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082P01AtanH5_exact : hsum (-q11EdgeS003G030082P01AtanDown ^ 2) 5 1 = q11EdgeS003G030082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge8 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (-1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1298215467071627874169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH6)) = q11EdgeS003G030082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P01AtanDown ^ 2) 5 0 q11EdgeS003G030082P01AtanH6 q11EdgeS003G030082P01AtanH5 q11EdgeS003G030082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5535ce92dfd44e94 : q11EdgeS003G030082P01AtanH4 = N3.frac (13286500076557276270900415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanH4_exact : hsum (-q11EdgeS003G030082P01AtanDown ^ 2) 4 2 = q11EdgeS003G030082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge8 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (-1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P01AtanH4 = N3.frac (13286500076557276270900415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5535ce92dfd44e94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1298215467071627874169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1298215467071627874169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH5) = N3.frac (-1298215467071627874169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1298215467071627874169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286500076557276270900415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH5)) = N3.frac (13286500076557276270900415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286500076557276270900415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286500076557276270900415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH5)) = q11EdgeS003G030082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P01AtanDown ^ 2) 4 1 q11EdgeS003G030082P01AtanH5 q11EdgeS003G030082P01AtanH4 q11EdgeS003G030082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fde10f9d6c9e3f6f : q11EdgeS003G030082P01AtanH3 = N3.frac (144567920916440943734711463059363813339563672593679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanH3_exact : hsum (-q11EdgeS003G030082P01AtanDown ^ 2) 3 3 = q11EdgeS003G030082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge8 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (-1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P01AtanH3 = N3.frac (144567920916440943734711463059363813339563672593679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fde10f9d6c9e3f6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P01AtanH4 = N3.frac (13286500076557276270900415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5535ce92dfd44e94
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1298215467071627874169 : Int) * (13286500076557276270900415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-17248739902635023921905054221172229481949880135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH4) = N3.frac (-17248739902635023921905054221172229481949880135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-17248739902635023921905054221172229481949880135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144567920916440943734711463059363813339563672593679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH4)) = N3.frac (144567920916440943734711463059363813339563672593679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144567920916440943734711463059363813339563672593679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144567920916440943734711463059363813339563672593679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH4)) = q11EdgeS003G030082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P01AtanDown ^ 2) 3 2 q11EdgeS003G030082P01AtanH4 q11EdgeS003G030082P01AtanH3 q11EdgeS003G030082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c5a10345b27824d6 : q11EdgeS003G030082P01AtanH2 = N3.frac (1223486614336539782698241388308807457652191038105846356205058114729401616013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanH2_exact : hsum (-q11EdgeS003G030082P01AtanDown ^ 2) 2 4 = q11EdgeS003G030082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge8 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (-1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P01AtanH2 = N3.frac (1223486614336539782698241388308807457652191038105846356205058114729401616013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c5a10345b27824d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P01AtanH3 = N3.frac (144567920916440943734711463059363813339563672593679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fde10f9d6c9e3f6f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1298215467071627874169 : Int) * (144567920916440943734711463059363813339563672593679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-187680310976111540596755941207014763251060485791516354642996553276777751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH3) = N3.frac (-187680310976111540596755941207014763251060485791516354642996553276777751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-187680310976111540596755941207014763251060485791516354642996553276777751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223486614336539782698241388308807457652191038105846356205058114729401616013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH3)) = N3.frac (1223486614336539782698241388308807457652191038105846356205058114729401616013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223486614336539782698241388308807457652191038105846356205058114729401616013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223486614336539782698241388308807457652191038105846356205058114729401616013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH3)) = q11EdgeS003G030082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P01AtanDown ^ 2) 2 3 q11EdgeS003G030082P01AtanH3 q11EdgeS003G030082P01AtanH2 q11EdgeS003G030082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cfa5ad3bb00e37d7 : q11EdgeS003G030082P01AtanH1 = N3.frac (2465476677242164349531831241158856673314815330281534993230237464119582710524073793859013765992277083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanH1_exact : hsum (-q11EdgeS003G030082P01AtanDown ^ 2) 1 5 = q11EdgeS003G030082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge8 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (-1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P01AtanH1 = N3.frac (2465476677242164349531831241158856673314815330281534993230237464119582710524073793859013765992277083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfa5ad3bb00e37d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P01AtanH2 = N3.frac (1223486614336539782698241388308807457652191038105846356205058114729401616013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c5a10345b27824d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1298215467071627874169 : Int) * (1223486614336539782698241388308807457652191038105846356205058114729401616013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1588349246486795634418829466976019051308393040398956058595592915081072752566041417507444419468197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH2) = N3.frac (-1588349246486795634418829466976019051308393040398956058595592915081072752566041417507444419468197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1588349246486795634418829466976019051308393040398956058595592915081072752566041417507444419468197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465476677242164349531831241158856673314815330281534993230237464119582710524073793859013765992277083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH2)) = N3.frac (2465476677242164349531831241158856673314815330281534993230237464119582710524073793859013765992277083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465476677242164349531831241158856673314815330281534993230237464119582710524073793859013765992277083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465476677242164349531831241158856673314815330281534993230237464119582710524073793859013765992277083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH2)) = q11EdgeS003G030082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P01AtanDown ^ 2) 1 4 q11EdgeS003G030082P01AtanH2 q11EdgeS003G030082P01AtanH1 q11EdgeS003G030082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b7a46325e8187a6 : q11EdgeS003G030082P01AtanH0 = N3.frac (8944295107615038121641437607490360426072895243051703170232920557881501844760040655993925801517548689330747314490243158178813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanH0_exact : hsum (-q11EdgeS003G030082P01AtanDown ^ 2) 0 6 = q11EdgeS003G030082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge8 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (-1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P01AtanH0 = N3.frac (8944295107615038121641437607490360426072895243051703170232920557881501844760040655993925801517548689330747314490243158178813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b7a46325e8187a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P01AtanH1 = N3.frac (2465476677242164349531831241158856673314815330281534993230237464119582710524073793859013765992277083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfa5ad3bb00e37d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1298215467071627874169 : Int) * (2465476677242164349531831241158856673314815330281534993230237464119582710524073793859013765992277083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3200719956100141516322323500075718479535329101556301725314112531842165528314083397795347598128896594657176395326906369027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH1) = N3.frac (-3200719956100141516322323500075718479535329101556301725314112531842165528314083397795347598128896594657176395326906369027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3200719956100141516322323500075718479535329101556301725314112531842165528314083397795347598128896594657176395326906369027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944295107615038121641437607490360426072895243051703170232920557881501844760040655993925801517548689330747314490243158178813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH1)) = N3.frac (8944295107615038121641437607490360426072895243051703170232920557881501844760040655993925801517548689330747314490243158178813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944295107615038121641437607490360426072895243051703170232920557881501844760040655993925801517548689330747314490243158178813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944295107615038121641437607490360426072895243051703170232920557881501844760040655993925801517548689330747314490243158178813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P01AtanDown ^ 2)) * q11EdgeS003G030082P01AtanH1)) = q11EdgeS003G030082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P01AtanDown ^ 2) 0 5 q11EdgeS003G030082P01AtanH1 q11EdgeS003G030082P01AtanH0 q11EdgeS003G030082P01AtanH1_exact hBridge33
theorem q11EdgeS003G030082P01AtanP0_exact : (q11EdgeS003G030082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G030082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_109f281bab40085c : q11EdgeS003G030082P01AtanP1 = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanP1_exact : (q11EdgeS003G030082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G030082P01AtanP1 = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_109f281bab40085c
  have hBridge2 : q11EdgeS003G030082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge10 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1298215467071627874169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P01AtanP0 * (q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1298215467071627874169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1298215467071627874169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P01AtanP0 * (q11EdgeS003G030082P01AtanDown ^ 2)) = q11EdgeS003G030082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P01AtanDown ^ 2) 0 q11EdgeS003G030082P01AtanP0 q11EdgeS003G030082P01AtanP1 q11EdgeS003G030082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c317b654c8572969 : q11EdgeS003G030082P01AtanP2 = N3.frac (1685363398944004917234181696203970097440561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanP2_exact : (q11EdgeS003G030082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G030082P01AtanP2 = N3.frac (1685363398944004917234181696203970097440561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c317b654c8572969
  have hBridge2 : q11EdgeS003G030082P01AtanP1 = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_109f281bab40085c
  have hBridge3 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge10 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1298215467071627874169 : Int) * (1298215467071627874169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1685363398944004917234181696203970097440561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P01AtanP1 * (q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (1685363398944004917234181696203970097440561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1685363398944004917234181696203970097440561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1685363398944004917234181696203970097440561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P01AtanP1 * (q11EdgeS003G030082P01AtanDown ^ 2)) = q11EdgeS003G030082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P01AtanDown ^ 2) 1 q11EdgeS003G030082P01AtanP1 q11EdgeS003G030082P01AtanP2 q11EdgeS003G030082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_159c9c14ad068e51 : q11EdgeS003G030082P01AtanP3 = N3.frac (2187964832145517647946068870788856393344214358454698172264768809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanP3_exact : (q11EdgeS003G030082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G030082P01AtanP3 = N3.frac (2187964832145517647946068870788856393344214358454698172264768809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_159c9c14ad068e51
  have hBridge2 : q11EdgeS003G030082P01AtanP2 = N3.frac (1685363398944004917234181696203970097440561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c317b654c8572969
  have hBridge3 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge10 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1685363398944004917234181696203970097440561 : Int) * (1298215467071627874169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2187964832145517647946068870788856393344214358454698172264768809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P01AtanP2 * (q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (2187964832145517647946068870788856393344214358454698172264768809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2187964832145517647946068870788856393344214358454698172264768809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2187964832145517647946068870788856393344214358454698172264768809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P01AtanP2 * (q11EdgeS003G030082P01AtanDown ^ 2)) = q11EdgeS003G030082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P01AtanDown ^ 2) 2 q11EdgeS003G030082P01AtanP2 q11EdgeS003G030082P01AtanP3 q11EdgeS003G030082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4815a220c4402f44 : q11EdgeS003G030082P01AtanP4 = N3.frac (2840449786500089074968163734289767723456367060619241941222309468992823949002927994721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanP4_exact : (q11EdgeS003G030082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G030082P01AtanP4 = N3.frac (2840449786500089074968163734289767723456367060619241941222309468992823949002927994721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4815a220c4402f44
  have hBridge2 : q11EdgeS003G030082P01AtanP3 = N3.frac (2187964832145517647946068870788856393344214358454698172264768809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_159c9c14ad068e51
  have hBridge3 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge10 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2187964832145517647946068870788856393344214358454698172264768809 : Int) * (1298215467071627874169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2840449786500089074968163734289767723456367060619241941222309468992823949002927994721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P01AtanP3 * (q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (2840449786500089074968163734289767723456367060619241941222309468992823949002927994721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2840449786500089074968163734289767723456367060619241941222309468992823949002927994721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2840449786500089074968163734289767723456367060619241941222309468992823949002927994721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P01AtanP3 * (q11EdgeS003G030082P01AtanDown ^ 2)) = q11EdgeS003G030082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P01AtanDown ^ 2) 3 q11EdgeS003G030082P01AtanP3 q11EdgeS003G030082P01AtanP4 q11EdgeS003G030082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_75041d9b2f77cdf8 : q11EdgeS003G030082P01AtanP5 = N3.frac (3687515846274718813892183987612565958069131050805196735489818495093079839304215552017247949125443284261849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanP5_exact : (q11EdgeS003G030082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G030082P01AtanP5 = N3.frac (3687515846274718813892183987612565958069131050805196735489818495093079839304215552017247949125443284261849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75041d9b2f77cdf8
  have hBridge2 : q11EdgeS003G030082P01AtanP4 = N3.frac (2840449786500089074968163734289767723456367060619241941222309468992823949002927994721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4815a220c4402f44
  have hBridge3 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge10 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2840449786500089074968163734289767723456367060619241941222309468992823949002927994721 : Int) * (1298215467071627874169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3687515846274718813892183987612565958069131050805196735489818495093079839304215552017247949125443284261849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P01AtanP4 * (q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (3687515846274718813892183987612565958069131050805196735489818495093079839304215552017247949125443284261849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3687515846274718813892183987612565958069131050805196735489818495093079839304215552017247949125443284261849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3687515846274718813892183987612565958069131050805196735489818495093079839304215552017247949125443284261849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P01AtanP4 * (q11EdgeS003G030082P01AtanDown ^ 2)) = q11EdgeS003G030082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P01AtanDown ^ 2) 4 q11EdgeS003G030082P01AtanP4 q11EdgeS003G030082P01AtanP5 q11EdgeS003G030082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f6bde93520653e8b : q11EdgeS003G030082P01AtanP6 = N3.frac (4787190106705563216303886829735695814120328914573057855101035569253454147797783214603087430399823905077640614979936818219278481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanP6_exact : (q11EdgeS003G030082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G030082P01AtanP6 = N3.frac (4787190106705563216303886829735695814120328914573057855101035569253454147797783214603087430399823905077640614979936818219278481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f6bde93520653e8b
  have hBridge2 : q11EdgeS003G030082P01AtanP5 = N3.frac (3687515846274718813892183987612565958069131050805196735489818495093079839304215552017247949125443284261849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75041d9b2f77cdf8
  have hBridge3 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36030757237 : Int) * (-36030757237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1298215467071627874169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P01AtanDown ^ 2) = (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanDown) := pow_two q11EdgeS003G030082P01AtanDown
  have hBridge10 : (q11EdgeS003G030082P01AtanDown ^ 2) = N3.frac (1298215467071627874169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3687515846274718813892183987612565958069131050805196735489818495093079839304215552017247949125443284261849 : Int) * (1298215467071627874169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4787190106705563216303886829735695814120328914573057855101035569253454147797783214603087430399823905077640614979936818219278481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P01AtanP5 * (q11EdgeS003G030082P01AtanDown ^ 2)) = N3.frac (4787190106705563216303886829735695814120328914573057855101035569253454147797783214603087430399823905077640614979936818219278481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4787190106705563216303886829735695814120328914573057855101035569253454147797783214603087430399823905077640614979936818219278481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4787190106705563216303886829735695814120328914573057855101035569253454147797783214603087430399823905077640614979936818219278481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P01AtanP5 * (q11EdgeS003G030082P01AtanDown ^ 2)) = q11EdgeS003G030082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P01AtanDown ^ 2) 5 q11EdgeS003G030082P01AtanP5 q11EdgeS003G030082P01AtanP6 q11EdgeS003G030082P01AtanP5_exact hBridge19
def q11EdgeS003G030082P01AtanSeries : QI := ⟨((-5064802499288219563078725970968037598352732391097156961767298105478441296141036284789452708208037082778251805733330456024619610601317098737046936098199752042733 : Rat) / (45045 * 2 ^ 520)), ((-5064802499147600398434413534751664971734563506057333485780657210542905806484855165322018343329240263322983806440560282340441370871932365051174235721868730275603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G030082P01AtanShifted : QI := ⟨((3129190240288364045776449145310160952484641224016984185521697736471189999726371290562514197451769582261989246676916919795479185035821614609058795642595122853941606684125940899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3129190240301774534377517379450266766582000748413350765860990511437476723990740752192996600022011914369831567911273360731866299758647045377658769352252625790082372551776285533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G030082P01AtanPositive : QI := ⟨((20032182738158722395595451248415131690347432065518575792026791815235140430193960900415609347677875437116845258086579733678362915701085050029445002626362318353402547180369726627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20032182738172132884270244422521578359712163654861741974271883910683432081179467791884036923677642051887046029975346350994180875767173452497350071996574525054586904810651792221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G030082P01AtanValue : QI := ⟨((1493769805739 : Rat) / 1099511627776), ((1493769805741 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_00d8cecb72c0a9f4 : q11EdgeS003G030082P01AtanSeries.lo = N3.frac (-5064802499288219563078725970968037598352732391097156961767298105478441296141036284789452708208037082778251805733330456024619610601317098737046936098199752042733) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be42040bfc607e5f : q11EdgeS003G030082P01AtanSeries.hi = N3.frac (-5064802499147600398434413534751664971734563506057333485780657210542905806484855165322018343329240263322983806440560282340441370871932365051174235721868730275603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanSeries_exact : atser q11EdgeS003G030082P01AtanRatio = q11EdgeS003G030082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082P01AtanRatio q11EdgeS003G030082P01AtanDown q11EdgeS003G030082P01AtanUp q11EdgeS003G030082P01AtanH0 q11EdgeS003G030082P01AtanP6 q11EdgeS003G030082P01AtanSeries
    q11EdgeS003G030082P01AtanDown_exact q11EdgeS003G030082P01AtanUp_exact q11EdgeS003G030082P01AtanH0_exact q11EdgeS003G030082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P01AtanDown = N3.frac (-36030757237) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082P01AtanUp = N3.frac (-9007689309) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G030082P01AtanH0 = N3.frac (8944295107615038121641437607490360426072895243051703170232920557881501844760040655993925801517548689330747314490243158178813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b7a46325e8187a6
  have hBridge7 : q11EdgeS003G030082P01AtanP6 = N3.frac (4787190106705563216303886829735695814120328914573057855101035569253454147797783214603087430399823905077640614979936818219278481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f6bde93520653e8b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-36030757237 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36030757236 rfl
  have hBridge11 : q11EdgeS003G030082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-36030757237 : Int) * (8944295107615038121641437607490360426072895243051703170232920557881501844760040655993925801517548689330747314490243158178813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-322269725678564228611363114395167269329464373768128027966045645366534999981516685394367369501069443020603688488187643637441002239819681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanH0) = N3.frac (-322269725678564228611363114395167269329464373768128027966045645366534999981516685394367369501069443020603688488187643637441002239819681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G030082P01AtanDown) = N3.frac (36030757237) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-36030757237) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (36030757237 : Int) * (4787190106705563216303886829735695814120328914573057855101035569253454147797783214603087430399823905077640614979936818219278481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (172486084582076274084002266781728408751846647827573559077901334703073307723012645172117316515422188971401800635073489122857021582209116997 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G030082P01AtanDown) * q11EdgeS003G030082P01AtanP6) = N3.frac (172486084582076274084002266781728408751846647827573559077901334703073307723012645172117316515422188971401800635073489122857021582209116997) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (172486084582076274084002266781728408751846647827573559077901334703073307723012645172117316515422188971401800635073489122857021582209116997 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (172486084582076274084002266781728408751846647827573559077901334703073307723012645172117316515422188971401800635073489122857021582209116997 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G030082P01AtanDown) * q11EdgeS003G030082P01AtanP6) / (13 : Rat)) = N3.frac (172486084582076274084002266781728408751846647827573559077901334703073307723012645172117316515422188971401800635073489122857021582209116997) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-322269725678564228611363114395167269329464373768128027966045645366534999981516685394367369501069443020603688488187643637441002239819681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (172486084582076274084002266781728408751846647827573559077901334703073307723012645172117316515422188971401800635073489122857021582209116997 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5064802499288219563078725970968037598352732391097156961767298105478441296141036284789452708208037082778251805733330456024619610601317098737046936098199752042733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanH0) - (((-q11EdgeS003G030082P01AtanDown) * q11EdgeS003G030082P01AtanP6) / (13 : Rat))) = N3.frac (-5064802499288219563078725970968037598352732391097156961767298105478441296141036284789452708208037082778251805733330456024619610601317098737046936098199752042733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-322269725678564228611363114395167269329464373768128027966045645366534999981516685394367369501069443020603688488187643637441002239819681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (172486084582076274084002266781728408751846647827573559077901334703073307723012645172117316515422188971401800635073489122857021582209116997 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5064802499288219561883397404814249018950596682299779089117000836033356531731180035297154685687559451735478802281454686452805132200257819115647776533490571253523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanH0) + (((-q11EdgeS003G030082P01AtanDown) * q11EdgeS003G030082P01AtanP6) / (13 : Rat))) = N3.frac (-5064802499288219561883397404814249018950596682299779089117000836033356531731180035297154685687559451735478802281454686452805132200257819115647776533490571253523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-9007689309 : Int) * 1099511627776 - (-36030757237 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G030082P01AtanUp - q11EdgeS003G030082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-5064802499288219561883397404814249018950596682299779089117000836033356531731180035297154685687559451735478802281454686452805132200257819115647776533490571253523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5064802499147600398434413534751664971734563506057333485780657210542905806484855165322018343329240263322983806440560282340441370871932365051174235721868730275603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanH0) + (((-q11EdgeS003G030082P01AtanDown) * q11EdgeS003G030082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P01AtanUp - q11EdgeS003G030082P01AtanDown)) = N3.frac (-5064802499147600398434413534751664971734563506057333485780657210542905806484855165322018343329240263322983806440560282340441370871932365051174235721868730275603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G030082P01AtanSeries.lo = N3.frac (-5064802499288219563078725970968037598352732391097156961767298105478441296141036284789452708208037082778251805733330456024619610601317098737046936098199752042733) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00d8cecb72c0a9f4
  have hBridge53 : q11EdgeS003G030082P01AtanSeries.hi = N3.frac (-5064802499147600398434413534751664971734563506057333485780657210542905806484855165322018343329240263322983806440560282340441370871932365051174235721868730275603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be42040bfc607e5f
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-5064802499288219563078725970968037598352732391097156961767298105478441296141036284789452708208037082778251805733330456024619610601317098737046936098199752042733 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5064802499288219563078725970968037598352732391097156961767298105478441296141036284789452708208037082778251805733330456024619610601317098737046936098199752042733 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanH0) - (((-q11EdgeS003G030082P01AtanDown) * q11EdgeS003G030082P01AtanP6) / (13 : Rat))) = q11EdgeS003G030082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-5064802499147600398434413534751664971734563506057333485780657210542905806484855165322018343329240263322983806440560282340441370871932365051174235721868730275603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5064802499147600398434413534751664971734563506057333485780657210542905806484855165322018343329240263322983806440560282340441370871932365051174235721868730275603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G030082P01AtanDown * q11EdgeS003G030082P01AtanH0) + (((-q11EdgeS003G030082P01AtanDown) * q11EdgeS003G030082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P01AtanUp - q11EdgeS003G030082P01AtanDown)) = q11EdgeS003G030082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4a580f901fad26fa : q11EdgeS003G030082P01AtanShifted.lo = N3.frac (3129190240288364045776449145310160952484641224016984185521697736471189999726371290562514197451769582261989246676916919795479185035821614609058795642595122853941606684125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5cc686cba6007ff : q11EdgeS003G030082P01AtanShifted.hi = N3.frac (3129190240301774534377517379450266766582000748413350765860990511437476723990740752192996600022011914369831567911273360731866299758647045377658769352252625790082372551776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanShifted_exact : atanS q11EdgeS003G030082P01AtanReduced = q11EdgeS003G030082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082P01AtanReduced q11EdgeS003G030082P01AtanRatio q11EdgeS003G030082P01AtanIndex q11EdgeS003G030082P01AtanSeries q11EdgeS003G030082P01AtanShifted
    q11EdgeS003G030082P01AtanIndex_exact q11EdgeS003G030082P01AtanRatio_exact q11EdgeS003G030082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G030082P01AtanSeries.lo = N3.frac (-5064802499288219563078725970968037598352732391097156961767298105478441296141036284789452708208037082778251805733330456024619610601317098737046936098199752042733) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00d8cecb72c0a9f4
  have hBridge9 : q11EdgeS003G030082P01AtanSeries.hi = N3.frac (-5064802499147600398434413534751664971734563506057333485780657210542905806484855165322018343329240263322983806440560282340441370871932365051174235721868730275603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be42040bfc607e5f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5064802499288219563078725970968037598352732391097156961767298105478441296141036284789452708208037082778251805733330456024619610601317098737046936098199752042733 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3129190240288364045776449145310160952484641224016984185521697736471189999726371290562514197451769582261989246676916919795479185035821614609058795642595122853941606684125940899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G030082P01AtanSeries.lo) = N3.frac (3129190240288364045776449145310160952484641224016984185521697736471189999726371290562514197451769582261989246676916919795479185035821614609058795642595122853941606684125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5064802499147600398434413534751664971734563506057333485780657210542905806484855165322018343329240263322983806440560282340441370871932365051174235721868730275603 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3129190240301774534377517379450266766582000748413350765860990511437476723990740752192996600022011914369831567911273360731866299758647045377658769352252625790082372551776285533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G030082P01AtanSeries.hi) = N3.frac (3129190240301774534377517379450266766582000748413350765860990511437476723990740752192996600022011914369831567911273360731866299758647045377658769352252625790082372551776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G030082P01AtanShifted.lo = N3.frac (3129190240288364045776449145310160952484641224016984185521697736471189999726371290562514197451769582261989246676916919795479185035821614609058795642595122853941606684125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a580f901fad26fa
  have hBridge21 : q11EdgeS003G030082P01AtanShifted.hi = N3.frac (3129190240301774534377517379450266766582000748413350765860990511437476723990740752192996600022011914369831567911273360731866299758647045377658769352252625790082372551776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5cc686cba6007ff
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3129190240288364045776449145310160952484641224016984185521697736471189999726371290562514197451769582261989246676916919795479185035821614609058795642595122853941606684125940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3129190240288364045776449145310160952484641224016984185521697736471189999726371290562514197451769582261989246676916919795479185035821614609058795642595122853941606684125940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G030082P01AtanSeries.lo) = q11EdgeS003G030082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3129190240301774534377517379450266766582000748413350765860990511437476723990740752192996600022011914369831567911273360731866299758647045377658769352252625790082372551776285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3129190240301774534377517379450266766582000748413350765860990511437476723990740752192996600022011914369831567911273360731866299758647045377658769352252625790082372551776285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G030082P01AtanSeries.hi) = q11EdgeS003G030082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G030082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b99715a1d0dcf236 : q11EdgeS003G030082P01AtanPositive.lo = N3.frac (20032182738158722395595451248415131690347432065518575792026791815235140430193960900415609347677875437116845258086579733678362915701085050029445002626362318353402547180369726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1bbfc8f09defadea : q11EdgeS003G030082P01AtanPositive.hi = N3.frac (20032182738172132884270244422521578359712163654861741974271883910683432081179467791884036923677642051887046029975346350994180875767173452497350071996574525054586904810651792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P01AtanPositive_exact : atanP q11EdgeS003G030082P01AtanMagnitude = q11EdgeS003G030082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082P01AtanMagnitude q11EdgeS003G030082P01AtanReduced q11EdgeS003G030082P01AtanShifted q11EdgeS003G030082P01AtanPositive
    q11EdgeS003G030082P01AtanReduced_exact q11EdgeS003G030082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P01AtanMagnitude = N3.frac (43870489676354329) (9452556445312500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9452556445312500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9452556445312499 rfl
  have hInt7 : (1 : Int) * 9452556445312500 < (43870489676354329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34417933231041828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082P01AtanShifted.lo = N3.frac (3129190240288364045776449145310160952484641224016984185521697736471189999726371290562514197451769582261989246676916919795479185035821614609058795642595122853941606684125940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a580f901fad26fa
  have hBridge24 : q11EdgeS003G030082P01AtanShifted.hi = N3.frac (3129190240301774534377517379450266766582000748413350765860990511437476723990740752192996600022011914369831567911273360731866299758647045377658769352252625790082372551776285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5cc686cba6007ff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3129190240301774534377517379450266766582000748413350765860990511437476723990740752192996600022011914369831567911273360731866299758647045377658769352252625790082372551776285533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20032182738158722395595451248415131690347432065518575792026791815235140430193960900415609347677875437116845258086579733678362915701085050029445002626362318353402547180369726627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P01AtanShifted.hi) = N3.frac (20032182738158722395595451248415131690347432065518575792026791815235140430193960900415609347677875437116845258086579733678362915701085050029445002626362318353402547180369726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3129190240288364045776449145310160952484641224016984185521697736471189999726371290562514197451769582261989246676916919795479185035821614609058795642595122853941606684125940899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20032182738172132884270244422521578359712163654861741974271883910683432081179467791884036923677642051887046029975346350994180875767173452497350071996574525054586904810651792221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P01AtanShifted.lo) = N3.frac (20032182738172132884270244422521578359712163654861741974271883910683432081179467791884036923677642051887046029975346350994180875767173452497350071996574525054586904810651792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082P01AtanPositive.lo = N3.frac (20032182738158722395595451248415131690347432065518575792026791815235140430193960900415609347677875437116845258086579733678362915701085050029445002626362318353402547180369726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b99715a1d0dcf236
  have hBridge46 : q11EdgeS003G030082P01AtanPositive.hi = N3.frac (20032182738172132884270244422521578359712163654861741974271883910683432081179467791884036923677642051887046029975346350994180875767173452497350071996574525054586904810651792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bbfc8f09defadea
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20032182738158722395595451248415131690347432065518575792026791815235140430193960900415609347677875437116845258086579733678362915701085050029445002626362318353402547180369726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20032182738158722395595451248415131690347432065518575792026791815235140430193960900415609347677875437116845258086579733678362915701085050029445002626362318353402547180369726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P01AtanShifted.hi) = q11EdgeS003G030082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20032182738172132884270244422521578359712163654861741974271883910683432081179467791884036923677642051887046029975346350994180875767173452497350071996574525054586904810651792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20032182738172132884270244422521578359712163654861741974271883910683432081179467791884036923677642051887046029975346350994180875767173452497350071996574525054586904810651792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P01AtanShifted.lo) = q11EdgeS003G030082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082P01AtanValue_exact : atanI q11EdgeS003G030082P01AtanArgument = q11EdgeS003G030082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082P01AtanArgument q11EdgeS003G030082P01AtanMagnitude q11EdgeS003G030082P01AtanPositive q11EdgeS003G030082P01AtanValue
    q11EdgeS003G030082P01AtanMagnitude_exact q11EdgeS003G030082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P01AtanArgument = N3.frac (43870489676354329) (9452556445312500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9452556445312500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9452556445312499 rfl
  have hInt7 : (0 : Int) * 9452556445312500 ≤ (43870489676354329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43870489676354329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P01AtanPositive.lo = N3.frac (20032182738158722395595451248415131690347432065518575792026791815235140430193960900415609347677875437116845258086579733678362915701085050029445002626362318353402547180369726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b99715a1d0dcf236
  have hBridge10 : q11EdgeS003G030082P01AtanPositive.hi = N3.frac (20032182738172132884270244422521578359712163654861741974271883910683432081179467791884036923677642051887046029975346350994180875767173452497350071996574525054586904810651792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bbfc8f09defadea
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1493769805739 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20032182738158722395595451248415131690347432065518575792026791815235140430193960900415609347677875437116845258086579733678362915701085050029445002626362318353402547180369726627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11102335953363942802946243325630390555366503961728552142442297647880425073963556459561028780282017270585708584543884241451145988921878340938944218607836790472957197164899991552 rfl
  have hInt13 : (20032182738158722395595451248415131690347432065518575792026791815235140430193960900415609347677875437116845258086579733678362915701085050029445002626362318353402547180369726627 : Int) * 1099511627776 < ((1493769805739 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3642652039904228250528169663729529825793360134672433201785188319708609611941300072910661350600018005300460484108710098409873143189062412069774133918507401527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G030082P01AtanPositive.lo) = N3.frac (1493769805739) 1099511627776 := root129_rdn_cert (1493769805739 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1493769805741 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20032182738172132884270244422521578359712163654861741974271883910683432081179467791884036923677642051887046029975346350994180875767173452497350071996574525054586904810651792221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11102336192189227711384782064820171818238863567304246851596725293756547210975270925758679851484556872448984929775563046750750791412656007814448422645680883613317128443444330495 rfl
  have hInt17 : (20032182738172132884270244422521578359712163654861741974271883910683432081179467791884036923677642051887046029975346350994180875767173452497350071996574525054586904810651792221 : Int) * 1099511627776 ≤ (1493769805741 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3642651801078943342089630924539748562921000529096738492630760673832487474929585606713010279397478403437184138877031293110268340698284745194269929880663308386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G030082P01AtanPositive.hi) = N3.frac (1493769805741) 1099511627776 := root129_rup_cert (1493769805741 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082P01AtanValue.lo = N3.frac (1493769805739) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G030082P01AtanValue.hi = N3.frac (1493769805741) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1493769805739 : Int) * 1099511627776 = (1493769805739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082P01AtanPositive.lo) = q11EdgeS003G030082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1493769805741 : Int) * 1099511627776 = (1493769805741 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082P01AtanPositive.hi) = q11EdgeS003G030082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082P01 : EV := ⟨⟨((-10896513851 : Rat) / 274877906944), ((-5448256925 : Rat) / 137438953472)⟩, ⟨((1510445916497 : Rat) / 2199023255552), ((1510445916499 : Rat) / 2199023255552)⟩, ⟨((1493769805739 : Rat) / 1099511627776), ((1493769805741 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G030082P01AtU_exact : edge q11EdgeS003G030082P01U q11EdgeS003G030082Y = q11EdgeS003G030082P01 := by
  refine q11Edge082_exact q11EdgeS003G030082P01U q11EdgeS003G030082Y q11EdgeS003G030082P01LogArgument q11EdgeS003G030082P01AtanArgument q11EdgeS003G030082P01LogValue q11EdgeS003G030082P01AtanValue q11EdgeS003G030082P01
    q11EdgeS003G030082P01LogArgument_exact q11EdgeS003G030082P01AtanArgument_exact q11EdgeS003G030082P01LogValue_exact q11EdgeS003G030082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P01U = N3.frac (307093427734480303) (158059355364422500) := rfl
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
  have hInt17 : 0 < (158059355364422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158059355364422499 rfl
  have hInt18 : (0 : Int) * 158059355364422500 ≤ (307093427734480303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307093427734480303 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082P01LogValue.lo = N3.frac (1510445916497) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G030082P01LogValue.hi = N3.frac (1510445916499) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1510445916497 : Int) * (2199023255552 : Int) = (1510445916497 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.lo) = N3.frac (1510445916497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1510445916499 : Int) * (2199023255552 : Int) = (1510445916499 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.hi) = N3.frac (1510445916499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082P01AtanValue.lo = N3.frac (1493769805739) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G030082P01AtanValue.hi = N3.frac (1493769805741) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1510445916497 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-688577339055 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.lo) - (1 : Rat)) = N3.frac (-688577339055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (69515239640784568261279744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (307093427734480303 : Int) * (-688577339055 : Int) * (69515239640784568261279744000 : Int) = (-42291515062137476822610026733 : Int) * 158059355364422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.lo) - (1 : Rat))) = N3.frac (-42291515062137476822610026733) (69515239640784568261279744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (1493769805739 : Int) * (69515239640784568261279744 : Int) = (39535841534143879406015625 : Int) * 63223742145769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082P01AtanValue.lo) = N3.frac (39535841534143879406015625) (69515239640784568261279744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (69515239640784568261279744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (69515239640784568261279744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-42291515062137476822610026733 : Int) * 69515239640784568261279744 + (39535841534143879406015625 : Int) * 69515239640784568261279744000) * (69515239640784568261279744000 : Int) = (-2755673527993597416594401733 : Int) * 69515239640784568261279744000 * 69515239640784568261279744 := rfl
  have hBridge57 : ((q11EdgeS003G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P01AtanValue.lo)) = N3.frac (-2755673527993597416594401733) (69515239640784568261279744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1510445916499 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-688577339053 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.hi) - (1 : Rat)) = N3.frac (-688577339053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (307093427734480303 : Int) * (-688577339053 : Int) * (347576198203922841306398720000 : Int) = (-211457575310073197257581173059 : Int) * 158059355364422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.hi) - (1 : Rat))) = N3.frac (-211457575310073197257581173059) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (1493769805741 : Int) * (69515239640784568261279744 : Int) = (39535841534196813722109375 : Int) * 63223742145769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082P01AtanValue.hi) = N3.frac (39535841534196813722109375) (69515239640784568261279744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-211457575310073197257581173059 : Int) * 69515239640784568261279744 + (39535841534196813722109375 : Int) * 347576198203922841306398720000) * (347576198203922841306398720000 : Int) = (-13778367639089128647034298059 : Int) * 347576198203922841306398720000 * 69515239640784568261279744 := rfl
  have hBridge77 : ((q11EdgeS003G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P01AtanValue.hi)) = N3.frac (-13778367639089128647034298059) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (69515239640784568261279744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-43586055404 : Int) * 69515239640784568261279744000 ≤ (-2755673527993597416594401733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22100251438619826107231240192 rfl
  have hInt80 : (-2755673527993597416594401733 : Int) * 1099511627776 < ((-43586055404 : Int)+1) * 69515239640784568261279744000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47414988202164742154048503807 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P01AtanValue.lo))) = N3.frac (-43586055404) 1099511627776 := root129_rdn_cert (-43586055404 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (347576198203922841306398720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-43586055400 : Int)-1) * 347576198203922841306398720000 < (-13778367639089128647034298059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34087732063872211962839433215 rfl
  have hInt84 : (-13778367639089128647034298059 : Int) * 1099511627776 ≤ (-43586055400 : Int) * 347576198203922841306398720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313488466140050629343559286784 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P01AtanValue.hi))) = N3.frac (-43586055400) 1099511627776 := root129_rup_cert (-43586055400 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082P01.g.lo = N3.frac (-10896513851) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-43586055404 : Int) * 274877906944 = (-10896513851 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P01AtanValue.lo))) = q11EdgeS003G030082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082P01.g.hi = N3.frac (-5448256925) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-43586055400 : Int) * 137438953472 = (-5448256925 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P01AtanValue.hi))) = q11EdgeS003G030082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082P01.l.lo = N3.frac (1510445916497) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1510445916497 : Int) * 2199023255552 = (1510445916497 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.lo) = q11EdgeS003G030082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082P01.l.hi = N3.frac (1510445916499) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1510445916499 : Int) * 2199023255552 = (1510445916499 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P01LogValue.hi) = q11EdgeS003G030082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082P01.a.lo = N3.frac (1493769805739) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1493769805739 : Int) * 1099511627776 = (1493769805739 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G030082P01AtanValue.lo = q11EdgeS003G030082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082P01.a.hi = N3.frac (1493769805741) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1493769805741 : Int) * 1099511627776 = (1493769805741 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G030082P01AtanValue.hi = q11EdgeS003G030082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082P01_exact : edge (q11EdgeS003G030082X - pinnedEdge 1) q11EdgeS003G030082Y = q11EdgeS003G030082P01 := by
  rw [q11EdgeS003G030082P01U_exact]
  exact q11EdgeS003G030082P01AtU_exact

end Li2Lean.P0.Q11Data
end
