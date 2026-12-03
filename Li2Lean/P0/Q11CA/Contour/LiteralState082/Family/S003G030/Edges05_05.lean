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
def q11EdgeS003G030082P05U : Rat := ((228063750052269053 : Rat) / 158059355364422500)
def q11EdgeS003G030082P05LogArgument : Rat := ((56391264432142977879347464057766809 : Rat) / 24982759818216795727778758506250000)
def q11EdgeS003G030082P05AtanArgument : Rat := ((17543365388636081 : Rat) / 5089838085937500)
theorem q11EdgeS003G030082P05U_exact : q11EdgeS003G030082X - pinnedEdge 5 = q11EdgeS003G030082P05U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 32 - (28 : Int) * 316118710728845000) * (158059355364422500 : Int) = (228063750052269053 : Int) * 316118710728845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G030082X - pinnedEdge 5) = N3.frac (228063750052269053) (158059355364422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082P05U = N3.frac (228063750052269053) (158059355364422500) := rfl
  have hInt9 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (228063750052269053 : Int) * 158059355364422500 = (228063750052269053 : Int) * 158059355364422500 := rfl
  have hBridge12 : (q11EdgeS003G030082X - pinnedEdge 5) = q11EdgeS003G030082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082P05LogArgument_exact : q11EdgeS003G030082P05U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082P05LogArgument := by
  have hBridge1 : q11EdgeS003G030082P05U = N3.frac (228063750052269053) (158059355364422500) := rfl
  have hInt2 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (228063750052269053 : Int) * (228063750052269053 : Int) * (24982759818216795727778758506250000 : Int) = (52013074087903852474989553901516809 : Int) * 158059355364422500 * 158059355364422500 := rfl
  have hBridge6 : (q11EdgeS003G030082P05U * q11EdgeS003G030082P05U) = N3.frac (52013074087903852474989553901516809) (24982759818216795727778758506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05U ^ 2) = (q11EdgeS003G030082P05U * q11EdgeS003G030082P05U) := pow_two q11EdgeS003G030082P05U
  have hBridge8 : (q11EdgeS003G030082P05U ^ 2) = N3.frac (52013074087903852474989553901516809) (24982759818216795727778758506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((52013074087903852474989553901516809 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 24982759818216795727778758506250000) * (24982759818216795727778758506250000 : Int) = (56391264432142977879347464057766809 : Int) * 24982759818216795727778758506250000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082P05U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (56391264432142977879347464057766809) (24982759818216795727778758506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082P05LogArgument = N3.frac (56391264432142977879347464057766809) (24982759818216795727778758506250000) := rfl
  have hInt23 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56391264432142977879347464057766809 : Int) * 24982759818216795727778758506250000 = (56391264432142977879347464057766809 : Int) * 24982759818216795727778758506250000 := rfl
  have hBridge26 : ((q11EdgeS003G030082P05U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082P05AtanArgument_exact : q11EdgeS003G030082P05U / q11EdgeS003G030082Y = q11EdgeS003G030082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G030082P05U = N3.frac (228063750052269053) (158059355364422500) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5089838085937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (228063750052269053 : Int) * 63223742145769 * (5089838085937500 : Int) = (17543365388636081 : Int) * 158059355364422500 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082P05U / q11EdgeS003G030082Y) = N3.frac (17543365388636081) (5089838085937500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082P05AtanArgument = N3.frac (17543365388636081) (5089838085937500) := rfl
  have hInt10 : (5089838085937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5089838085937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17543365388636081 : Int) * 5089838085937500 = (17543365388636081 : Int) * 5089838085937500 := rfl
  have hBridge13 : (q11EdgeS003G030082P05U / q11EdgeS003G030082Y) = q11EdgeS003G030082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082P05LogK : Int := 1
def q11EdgeS003G030082P05LogDown : Rat := ((620456380713 : Rat) / 549755813888)
def q11EdgeS003G030082P05LogUp : Rat := ((1240912761427 : Rat) / 1099511627776)
def q11EdgeS003G030082P05LogY : Rat := ((70700566825 : Rat) / 1170212194601)
theorem q11EdgeS003G030082P05LogK_exact : logRed q11EdgeS003G030082P05LogArgument = q11EdgeS003G030082P05LogK := by
  have hBridge1 : q11EdgeS003G030082P05LogArgument = N3.frac (56391264432142977879347464057766809) (24982759818216795727778758506250000) := rfl
  have hInt2 : (24982759818216795727778758506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3141942157593839988403097471893911 : Int) * 56391264432142977879347464057766809 + (7092014346236411368098528580538308 : Int) * 24982759818216795727778758506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082P05LogArgument.num = (56391264432142977879347464057766809 : Int) ∧ q11EdgeS003G030082P05LogArgument.den = (24982759818216795727778758506250000 : Nat) := N3.canonical hInt2 (-3141942157593839988403097471893911) (7092014346236411368098528580538308) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 115 ≤ 56391264432142977879347464057766809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (56391264432142977879347464057766809 : Nat) < 2 ^ (115 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 56391264432142977879347464057766809 = 115 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 114 ≤ 24982759818216795727778758506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24982759818216795727778758506250000 : Nat) < 2 ^ (114 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24982759818216795727778758506250000 = 114 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49965519636433591455557517012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56391264432142977879347464057766809 : Int) * 1 * (49965519636433591455557517012500000 : Int) = (56391264432142977879347464057766809 : Int) * 24982759818216795727778758506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082P05LogArgument / pow2z (1 : Int)) = N3.frac (56391264432142977879347464057766809) (49965519636433591455557517012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49965519636433591455557517012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49965519636433591455557517012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (56391264432142977879347464057766809 : Int) * 3 ≤ (4 : Int) * 49965519636433591455557517012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30688285249305432184187675876699573 rfl
  have hBridge42 : (q11EdgeS003G030082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49965519636433591455557517012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49965519636433591455557517012499999 rfl
  have hInt45 : (2 : Int) * 49965519636433591455557517012500000 ≤ (56391264432142977879347464057766809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69242754023561750726927358148300427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G030082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (115 : Int) - 114 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G030082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 56391264432142977879347464057766809 : Int) - (Nat.log2 24982759818216795727778758506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G030082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G030082P05LogDown_exact : rdn (q11EdgeS003G030082P05LogArgument / pow2z q11EdgeS003G030082P05LogK) = q11EdgeS003G030082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G030082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P05LogArgument = N3.frac (56391264432142977879347464057766809) (24982759818216795727778758506250000) := rfl
  have hInt10 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49965519636433591455557517012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56391264432142977879347464057766809 : Int) * 1 * (49965519636433591455557517012500000 : Int) = (56391264432142977879347464057766809 : Int) * 24982759818216795727778758506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P05LogArgument / pow2z q11EdgeS003G030082P05LogK) = N3.frac (56391264432142977879347464057766809) (49965519636433591455557517012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49965519636433591455557517012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1240912761426 : Int) * 49965519636433591455557517012500000 ≤ (56391264432142977879347464057766809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542372706693548499489499190286784 rfl
  have hInt18 : (56391264432142977879347464057766809 : Int) * 1099511627776 < ((1240912761426 : Int)+1) * 49965519636433591455557517012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49423146929740042956068017822213215 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082P05LogArgument / pow2z q11EdgeS003G030082P05LogK)) = N3.frac (1240912761426) 1099511627776 := root129_rdn_cert (1240912761426 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P05LogDown = N3.frac (620456380713) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1240912761426 : Int) * 549755813888 = (620456380713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082P05LogArgument / pow2z q11EdgeS003G030082P05LogK)) = q11EdgeS003G030082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P05LogUp_exact : rup (q11EdgeS003G030082P05LogArgument / pow2z q11EdgeS003G030082P05LogK) = q11EdgeS003G030082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G030082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P05LogArgument = N3.frac (56391264432142977879347464057766809) (24982759818216795727778758506250000) := rfl
  have hInt10 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49965519636433591455557517012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56391264432142977879347464057766809 : Int) * 1 * (49965519636433591455557517012500000 : Int) = (56391264432142977879347464057766809 : Int) * 24982759818216795727778758506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P05LogArgument / pow2z q11EdgeS003G030082P05LogK) = N3.frac (56391264432142977879347464057766809) (49965519636433591455557517012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49965519636433591455557517012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1240912761427 : Int)-1) * 49965519636433591455557517012500000 < (56391264432142977879347464057766809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542372706693548499489499190286783 rfl
  have hInt18 : (56391264432142977879347464057766809 : Int) * 1099511627776 ≤ (1240912761427 : Int) * 49965519636433591455557517012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49423146929740042956068017822213216 rfl
  have hBridge19 : (rup (q11EdgeS003G030082P05LogArgument / pow2z q11EdgeS003G030082P05LogK)) = N3.frac (1240912761427) 1099511627776 := root129_rup_cert (1240912761427 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P05LogUp = N3.frac (1240912761427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1240912761427 : Int) * 1099511627776 = (1240912761427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082P05LogArgument / pow2z q11EdgeS003G030082P05LogK)) = q11EdgeS003G030082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P05LogY_exact : logCoordinate q11EdgeS003G030082P05LogDown = q11EdgeS003G030082P05LogY := by
  have hBridge1 : q11EdgeS003G030082P05LogDown = N3.frac (620456380713) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((620456380713 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (70700566825 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082P05LogDown - (1 : Rat)) = N3.frac (70700566825) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((620456380713 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1170212194601 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082P05LogDown + (1 : Rat)) = N3.frac (1170212194601) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70700566825 : Int) * 549755813888 * (1170212194601 : Int) = (70700566825 : Int) * 549755813888 * (1170212194601 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082P05LogDown - (1 : Rat)) / (q11EdgeS003G030082P05LogDown + (1 : Rat))) = N3.frac (70700566825) (1170212194601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082P05LogDown = ((q11EdgeS003G030082P05LogDown - (1 : Rat)) / (q11EdgeS003G030082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082P05LogDown = N3.frac (70700566825) (1170212194601) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt23 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70700566825 : Int) * 1170212194601 = (70700566825 : Int) * 1170212194601 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082P05LogDown = q11EdgeS003G030082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082P05LogH0 : Rat := ((477321116583159565687377670504423864215116716218716996775568816050868179959447018986002862604599711523781730437126403114724 : Rat) / 476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099)
def q11EdgeS003G030082P05LogH1 : Rat := ((116301012134499644857471469133490284521705988636469326449759972684064105920403042292852094119426433 : Rat) / 348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299)
def q11EdgeS003G030082P05LogH2 : Rat := ((254892456944291090130704145169768810409532296136199708502636169201696670624 : Rat) / 1271138626648483329810185685697438637623090540657500887965308838215130962495)
def q11EdgeS003G030082P05LogH3 : Rat := ((186178093459049457714522515004425713865121667669199 : Rat) / 1299546167113473925814956798014282877000853962711893)
def q11EdgeS003G030082P05LogH4 : Rat := ((15108349515666162244266836 : Rat) / 135570261458895980661370899)
def q11EdgeS003G030082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P05LogP1 : Rat := ((4998570149376290580625 : Rat) / 1369396580392888693549201)
def q11EdgeS003G030082P05LogP2 : Rat := ((24985703538235711928465600127317099625390625 : Rat) / 1875246994391737266688249347783957975470207738401)
def q11EdgeS003G030082P05LogP3 : Rat := ((124892791867390594663118205099450412781983885930982333273681640625 : Rat) / 2567956821512087534970072092318057853784021294257577551445068360030567601)
def q11EdgeS003G030082P05LogP4 : Rat := ((624285381300604574174079056138021185307632728907758003324557607021641624707183837890625 : Rat) / 3516551289975244299743289935221036101973694472648259259974716998453016986367450713202183250036801)
def q11EdgeS003G030082P05LogP5 : Rat := ((3120534271661197528724711912457103008667158302531688368738929894227239084504624101837067803921604156494140625 : Rat) / 4815553311268301070850087335527643944931670576733017563542862151598937160217957045925732501515594084535383189894554146001)
def q11EdgeS003G030082P05LogP6 : Rat := ((15598209460431346261619518505599413303466083229229208011577358167222335739430840118707641630149155045931089901561796665191650390625 : Rat) / 6594402237150463398013178964131521542250385331117507433995138006709775617973560150865053647803063601198525123787597008711349246093343098230895201)
theorem q11EdgeS003G030082P05LogH6_exact : hsum (q11EdgeS003G030082P05LogY ^ 2) 6 0 = q11EdgeS003G030082P05LogH6 := by
  have hBridge1 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt2 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge6 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge8 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082P05LogH5_exact : hsum (q11EdgeS003G030082P05LogY ^ 2) 5 1 = q11EdgeS003G030082P05LogH5 := by
  have hBridge1 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt2 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge6 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge8 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4998570149376290580625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1369396580392888693549201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH6)) = q11EdgeS003G030082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P05LogY ^ 2) 5 0 q11EdgeS003G030082P05LogH6 q11EdgeS003G030082P05LogH5 q11EdgeS003G030082P05LogH6_exact hBridge32
theorem q11EdgeS003G030082P05LogH4_exact : hsum (q11EdgeS003G030082P05LogY ^ 2) 4 2 = q11EdgeS003G030082P05LogH4 := by
  have hBridge1 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt2 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge6 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge8 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P05LogH4 = N3.frac (15108349515666162244266836) (135570261458895980661370899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15063362384321775629041211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4998570149376290580625 : Int) * (1 : Int) * (15063362384321775629041211 : Int) = (4998570149376290580625 : Int) * 1369396580392888693549201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH5) = N3.frac (4998570149376290580625) (15063362384321775629041211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15063362384321775629041211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (135570261458895980661370899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15063362384321775629041211 + (4998570149376290580625 : Int) * 9) * (135570261458895980661370899 : Int) = (15108349515666162244266836 : Int) * 9 * 15063362384321775629041211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH5)) = N3.frac (15108349515666162244266836) (135570261458895980661370899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135570261458895980661370899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135570261458895980661370899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15108349515666162244266836 : Int) * 135570261458895980661370899 = (15108349515666162244266836 : Int) * 135570261458895980661370899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH5)) = q11EdgeS003G030082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P05LogY ^ 2) 4 1 q11EdgeS003G030082P05LogH5 q11EdgeS003G030082P05LogH4 q11EdgeS003G030082P05LogH5_exact hBridge32
theorem q11EdgeS003G030082P05LogH3_exact : hsum (q11EdgeS003G030082P05LogY ^ 2) 3 3 = q11EdgeS003G030082P05LogH3 := by
  have hBridge1 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt2 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge6 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge8 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P05LogH3 = N3.frac (186178093459049457714522515004425713865121667669199) (1299546167113473925814956798014282877000853962711893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P05LogH4 = N3.frac (15108349515666162244266836) (135570261458895980661370899) := rfl
  have hInt19 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (135570261458895980661370899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (185649452444781989402136685430611839571550566101699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4998570149376290580625 : Int) * (15108349515666162244266836 : Int) * (185649452444781989402136685430611839571550566101699 : Int) = (75520144895352616055118510544839184795871652500 : Int) * 1369396580392888693549201 * 135570261458895980661370899 := rfl
  have hBridge23 : ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH4) = N3.frac (75520144895352616055118510544839184795871652500) (185649452444781989402136685430611839571550566101699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185649452444781989402136685430611839571550566101699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1299546167113473925814956798014282877000853962711893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 185649452444781989402136685430611839571550566101699 + (75520144895352616055118510544839184795871652500 : Int) * 7) * (1299546167113473925814956798014282877000853962711893 : Int) = (186178093459049457714522515004425713865121667669199 : Int) * 7 * 185649452444781989402136685430611839571550566101699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH4)) = N3.frac (186178093459049457714522515004425713865121667669199) (1299546167113473925814956798014282877000853962711893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1299546167113473925814956798014282877000853962711893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1299546167113473925814956798014282877000853962711893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186178093459049457714522515004425713865121667669199 : Int) * 1299546167113473925814956798014282877000853962711893 = (186178093459049457714522515004425713865121667669199 : Int) * 1299546167113473925814956798014282877000853962711893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH4)) = q11EdgeS003G030082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P05LogY ^ 2) 3 2 q11EdgeS003G030082P05LogH4 q11EdgeS003G030082P05LogH3 q11EdgeS003G030082P05LogH4_exact hBridge32
theorem q11EdgeS003G030082P05LogH2_exact : hsum (q11EdgeS003G030082P05LogY ^ 2) 2 4 = q11EdgeS003G030082P05LogH2 := by
  have hBridge1 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt2 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge6 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge8 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P05LogH2 = N3.frac (254892456944291090130704145169768810409532296136199708502636169201696670624) (1271138626648483329810185685697438637623090540657500887965308838215130962495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P05LogH3 = N3.frac (186178093459049457714522515004425713865121667669199) (1299546167113473925814956798014282877000853962711893) := rfl
  have hInt19 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1299546167113473925814956798014282877000853962711893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (254227725329696665962037137139487727524618108131500177593061767643026192499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4998570149376290580625 : Int) * (186178093459049457714522515004425713865121667669199 : Int) * (254227725329696665962037137139487727524618108131500177593061767643026192499 : Int) = (132946322918884833733401606056216576982837600939906181914880311734095625 : Int) * 1369396580392888693549201 * 1299546167113473925814956798014282877000853962711893 := rfl
  have hBridge23 : ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH3) = N3.frac (132946322918884833733401606056216576982837600939906181914880311734095625) (254227725329696665962037137139487727524618108131500177593061767643026192499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (254227725329696665962037137139487727524618108131500177593061767643026192499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1271138626648483329810185685697438637623090540657500887965308838215130962495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 254227725329696665962037137139487727524618108131500177593061767643026192499 + (132946322918884833733401606056216576982837600939906181914880311734095625 : Int) * 5) * (1271138626648483329810185685697438637623090540657500887965308838215130962495 : Int) = (254892456944291090130704145169768810409532296136199708502636169201696670624 : Int) * 5 * 254227725329696665962037137139487727524618108131500177593061767643026192499 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH3)) = N3.frac (254892456944291090130704145169768810409532296136199708502636169201696670624) (1271138626648483329810185685697438637623090540657500887965308838215130962495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1271138626648483329810185685697438637623090540657500887965308838215130962495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1271138626648483329810185685697438637623090540657500887965308838215130962495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (254892456944291090130704145169768810409532296136199708502636169201696670624 : Int) * 1271138626648483329810185685697438637623090540657500887965308838215130962495 = (254892456944291090130704145169768810409532296136199708502636169201696670624 : Int) * 1271138626648483329810185685697438637623090540657500887965308838215130962495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH3)) = q11EdgeS003G030082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P05LogY ^ 2) 2 3 q11EdgeS003G030082P05LogH3 q11EdgeS003G030082P05LogH2 q11EdgeS003G030082P05LogH3_exact hBridge32
theorem q11EdgeS003G030082P05LogH1_exact : hsum (q11EdgeS003G030082P05LogY ^ 2) 1 5 = q11EdgeS003G030082P05LogH1 := by
  have hBridge1 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt2 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge6 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge8 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P05LogH1 = N3.frac (116301012134499644857471469133490284521705988636469326449759972684064105920403042292852094119426433) (348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P05LogH2 = N3.frac (254892456944291090130704145169768810409532296136199708502636169201696670624) (1271138626648483329810185685697438637623090540657500887965308838215130962495) := rfl
  have hInt19 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1271138626648483329810185685697438637623090540657500887965308838215130962495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4998570149376290580625 : Int) * (254892456944291090130704145169768810409532296136199708502636169201696670624 : Int) * (348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 : Int) = (254819565316582965942901271196093156574071039076770870594311735114545370277168757180046868212000 : Int) * 1369396580392888693549201 * 1271138626648483329810185685697438637623090540657500887965308838215130962495 := rfl
  have hBridge23 : ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH2) = N3.frac (254819565316582965942901271196093156574071039076770870594311735114545370277168757180046868212000) (348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 + (254819565316582965942901271196093156574071039076770870594311735114545370277168757180046868212000 : Int) * 3) * (348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 : Int) = (116301012134499644857471469133490284521705988636469326449759972684064105920403042292852094119426433 : Int) * 3 * 348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH2)) = N3.frac (116301012134499644857471469133490284521705988636469326449759972684064105920403042292852094119426433) (348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116301012134499644857471469133490284521705988636469326449759972684064105920403042292852094119426433 : Int) * 348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 = (116301012134499644857471469133490284521705988636469326449759972684064105920403042292852094119426433 : Int) * 348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH2)) = q11EdgeS003G030082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P05LogY ^ 2) 1 4 q11EdgeS003G030082P05LogH2 q11EdgeS003G030082P05LogH1 q11EdgeS003G030082P05LogH2_exact hBridge32
theorem q11EdgeS003G030082P05LogH0_exact : hsum (q11EdgeS003G030082P05LogY ^ 2) 0 6 = q11EdgeS003G030082P05LogH0 := by
  have hBridge1 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt2 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge6 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge8 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P05LogH0 = N3.frac (477321116583159565687377670504423864215116716218716996775568816050868179959447018986002862604599711523781730437126403114724) (476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P05LogH1 = N3.frac (116301012134499644857471469133490284521705988636469326449759972684064105920403042292852094119426433) (348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299) := rfl
  have hInt19 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4998570149376290580625 : Int) * (116301012134499644857471469133490284521705988636469326449759972684064105920403042292852094119426433 : Int) * (476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 : Int) = (581338767597759673219024287187113666881329122148257984825463042573401097869271439355344954555897154778794637565542660625 : Int) * 1369396580392888693549201 * 348138577707549185674585703586882574095395752792177666737496982846848681650377620607016141753643299 := rfl
  have hBridge23 : ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH1) = N3.frac (581338767597759673219024287187113666881329122148257984825463042573401097869271439355344954555897154778794637565542660625) (476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 + (581338767597759673219024287187113666881329122148257984825463042573401097869271439355344954555897154778794637565542660625 : Int) * 1) * (476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 : Int) = (477321116583159565687377670504423864215116716218716996775568816050868179959447018986002862604599711523781730437126403114724 : Int) * 1 * 476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH1)) = N3.frac (477321116583159565687377670504423864215116716218716996775568816050868179959447018986002862604599711523781730437126403114724) (476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (477321116583159565687377670504423864215116716218716996775568816050868179959447018986002862604599711523781730437126403114724 : Int) * 476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 = (477321116583159565687377670504423864215116716218716996775568816050868179959447018986002862604599711523781730437126403114724 : Int) * 476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P05LogY ^ 2) * q11EdgeS003G030082P05LogH1)) = q11EdgeS003G030082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P05LogY ^ 2) 0 5 q11EdgeS003G030082P05LogH1 q11EdgeS003G030082P05LogH0 q11EdgeS003G030082P05LogH1_exact hBridge32
theorem q11EdgeS003G030082P05LogP0_exact : (q11EdgeS003G030082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P05LogP0 := by
  have hBridge1 : q11EdgeS003G030082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082P05LogP1_exact : (q11EdgeS003G030082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P05LogP1 := by
  have hBridge1 : q11EdgeS003G030082P05LogP1 = N3.frac (4998570149376290580625) (1369396580392888693549201) := rfl
  have hBridge2 : q11EdgeS003G030082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt4 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge8 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge10 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4998570149376290580625 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1 * 1369396580392888693549201 := rfl
  have hBridge15 : (q11EdgeS003G030082P05LogP0 * (q11EdgeS003G030082P05LogY ^ 2)) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4998570149376290580625 : Int) * 1369396580392888693549201 = (4998570149376290580625 : Int) * 1369396580392888693549201 := rfl
  have hBridge19 : (q11EdgeS003G030082P05LogP0 * (q11EdgeS003G030082P05LogY ^ 2)) = q11EdgeS003G030082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P05LogY ^ 2) 0 q11EdgeS003G030082P05LogP0 q11EdgeS003G030082P05LogP1 q11EdgeS003G030082P05LogP0_exact hBridge19
theorem q11EdgeS003G030082P05LogP2_exact : (q11EdgeS003G030082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P05LogP2 := by
  have hBridge1 : q11EdgeS003G030082P05LogP2 = N3.frac (24985703538235711928465600127317099625390625) (1875246994391737266688249347783957975470207738401) := rfl
  have hBridge2 : q11EdgeS003G030082P05LogP1 = N3.frac (4998570149376290580625) (1369396580392888693549201) := rfl
  have hBridge3 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt4 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge8 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge10 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge9.trans hBridge8
  have hInt11 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1875246994391737266688249347783957975470207738401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4998570149376290580625 : Int) * (4998570149376290580625 : Int) * (1875246994391737266688249347783957975470207738401 : Int) = (24985703538235711928465600127317099625390625 : Int) * 1369396580392888693549201 * 1369396580392888693549201 := rfl
  have hBridge15 : (q11EdgeS003G030082P05LogP1 * (q11EdgeS003G030082P05LogY ^ 2)) = N3.frac (24985703538235711928465600127317099625390625) (1875246994391737266688249347783957975470207738401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1875246994391737266688249347783957975470207738401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1875246994391737266688249347783957975470207738401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24985703538235711928465600127317099625390625 : Int) * 1875246994391737266688249347783957975470207738401 = (24985703538235711928465600127317099625390625 : Int) * 1875246994391737266688249347783957975470207738401 := rfl
  have hBridge19 : (q11EdgeS003G030082P05LogP1 * (q11EdgeS003G030082P05LogY ^ 2)) = q11EdgeS003G030082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P05LogY ^ 2) 1 q11EdgeS003G030082P05LogP1 q11EdgeS003G030082P05LogP2 q11EdgeS003G030082P05LogP1_exact hBridge19
theorem q11EdgeS003G030082P05LogP3_exact : (q11EdgeS003G030082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P05LogP3 := by
  have hBridge1 : q11EdgeS003G030082P05LogP3 = N3.frac (124892791867390594663118205099450412781983885930982333273681640625) (2567956821512087534970072092318057853784021294257577551445068360030567601) := rfl
  have hBridge2 : q11EdgeS003G030082P05LogP2 = N3.frac (24985703538235711928465600127317099625390625) (1875246994391737266688249347783957975470207738401) := rfl
  have hBridge3 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt4 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge8 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge10 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge9.trans hBridge8
  have hInt11 : (1875246994391737266688249347783957975470207738401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2567956821512087534970072092318057853784021294257577551445068360030567601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24985703538235711928465600127317099625390625 : Int) * (4998570149376290580625 : Int) * (2567956821512087534970072092318057853784021294257577551445068360030567601 : Int) = (124892791867390594663118205099450412781983885930982333273681640625 : Int) * 1875246994391737266688249347783957975470207738401 * 1369396580392888693549201 := rfl
  have hBridge15 : (q11EdgeS003G030082P05LogP2 * (q11EdgeS003G030082P05LogY ^ 2)) = N3.frac (124892791867390594663118205099450412781983885930982333273681640625) (2567956821512087534970072092318057853784021294257577551445068360030567601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2567956821512087534970072092318057853784021294257577551445068360030567601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2567956821512087534970072092318057853784021294257577551445068360030567601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124892791867390594663118205099450412781983885930982333273681640625 : Int) * 2567956821512087534970072092318057853784021294257577551445068360030567601 = (124892791867390594663118205099450412781983885930982333273681640625 : Int) * 2567956821512087534970072092318057853784021294257577551445068360030567601 := rfl
  have hBridge19 : (q11EdgeS003G030082P05LogP2 * (q11EdgeS003G030082P05LogY ^ 2)) = q11EdgeS003G030082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P05LogY ^ 2) 2 q11EdgeS003G030082P05LogP2 q11EdgeS003G030082P05LogP3 q11EdgeS003G030082P05LogP2_exact hBridge19
theorem q11EdgeS003G030082P05LogP4_exact : (q11EdgeS003G030082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P05LogP4 := by
  have hBridge1 : q11EdgeS003G030082P05LogP4 = N3.frac (624285381300604574174079056138021185307632728907758003324557607021641624707183837890625) (3516551289975244299743289935221036101973694472648259259974716998453016986367450713202183250036801) := rfl
  have hBridge2 : q11EdgeS003G030082P05LogP3 = N3.frac (124892791867390594663118205099450412781983885930982333273681640625) (2567956821512087534970072092318057853784021294257577551445068360030567601) := rfl
  have hBridge3 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt4 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge8 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge10 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge9.trans hBridge8
  have hInt11 : (2567956821512087534970072092318057853784021294257577551445068360030567601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3516551289975244299743289935221036101973694472648259259974716998453016986367450713202183250036801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124892791867390594663118205099450412781983885930982333273681640625 : Int) * (4998570149376290580625 : Int) * (3516551289975244299743289935221036101973694472648259259974716998453016986367450713202183250036801 : Int) = (624285381300604574174079056138021185307632728907758003324557607021641624707183837890625 : Int) * 2567956821512087534970072092318057853784021294257577551445068360030567601 * 1369396580392888693549201 := rfl
  have hBridge15 : (q11EdgeS003G030082P05LogP3 * (q11EdgeS003G030082P05LogY ^ 2)) = N3.frac (624285381300604574174079056138021185307632728907758003324557607021641624707183837890625) (3516551289975244299743289935221036101973694472648259259974716998453016986367450713202183250036801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3516551289975244299743289935221036101973694472648259259974716998453016986367450713202183250036801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3516551289975244299743289935221036101973694472648259259974716998453016986367450713202183250036801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (624285381300604574174079056138021185307632728907758003324557607021641624707183837890625 : Int) * 3516551289975244299743289935221036101973694472648259259974716998453016986367450713202183250036801 = (624285381300604574174079056138021185307632728907758003324557607021641624707183837890625 : Int) * 3516551289975244299743289935221036101973694472648259259974716998453016986367450713202183250036801 := rfl
  have hBridge19 : (q11EdgeS003G030082P05LogP3 * (q11EdgeS003G030082P05LogY ^ 2)) = q11EdgeS003G030082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P05LogY ^ 2) 3 q11EdgeS003G030082P05LogP3 q11EdgeS003G030082P05LogP4 q11EdgeS003G030082P05LogP3_exact hBridge19
theorem q11EdgeS003G030082P05LogP5_exact : (q11EdgeS003G030082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P05LogP5 := by
  have hBridge1 : q11EdgeS003G030082P05LogP5 = N3.frac (3120534271661197528724711912457103008667158302531688368738929894227239084504624101837067803921604156494140625) (4815553311268301070850087335527643944931670576733017563542862151598937160217957045925732501515594084535383189894554146001) := rfl
  have hBridge2 : q11EdgeS003G030082P05LogP4 = N3.frac (624285381300604574174079056138021185307632728907758003324557607021641624707183837890625) (3516551289975244299743289935221036101973694472648259259974716998453016986367450713202183250036801) := rfl
  have hBridge3 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt4 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge8 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge10 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge9.trans hBridge8
  have hInt11 : (3516551289975244299743289935221036101973694472648259259974716998453016986367450713202183250036801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4815553311268301070850087335527643944931670576733017563542862151598937160217957045925732501515594084535383189894554146001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (624285381300604574174079056138021185307632728907758003324557607021641624707183837890625 : Int) * (4998570149376290580625 : Int) * (4815553311268301070850087335527643944931670576733017563542862151598937160217957045925732501515594084535383189894554146001 : Int) = (3120534271661197528724711912457103008667158302531688368738929894227239084504624101837067803921604156494140625 : Int) * 3516551289975244299743289935221036101973694472648259259974716998453016986367450713202183250036801 * 1369396580392888693549201 := rfl
  have hBridge15 : (q11EdgeS003G030082P05LogP4 * (q11EdgeS003G030082P05LogY ^ 2)) = N3.frac (3120534271661197528724711912457103008667158302531688368738929894227239084504624101837067803921604156494140625) (4815553311268301070850087335527643944931670576733017563542862151598937160217957045925732501515594084535383189894554146001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4815553311268301070850087335527643944931670576733017563542862151598937160217957045925732501515594084535383189894554146001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4815553311268301070850087335527643944931670576733017563542862151598937160217957045925732501515594084535383189894554146001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3120534271661197528724711912457103008667158302531688368738929894227239084504624101837067803921604156494140625 : Int) * 4815553311268301070850087335527643944931670576733017563542862151598937160217957045925732501515594084535383189894554146001 = (3120534271661197528724711912457103008667158302531688368738929894227239084504624101837067803921604156494140625 : Int) * 4815553311268301070850087335527643944931670576733017563542862151598937160217957045925732501515594084535383189894554146001 := rfl
  have hBridge19 : (q11EdgeS003G030082P05LogP4 * (q11EdgeS003G030082P05LogY ^ 2)) = q11EdgeS003G030082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P05LogY ^ 2) 4 q11EdgeS003G030082P05LogP4 q11EdgeS003G030082P05LogP5 q11EdgeS003G030082P05LogP4_exact hBridge19
theorem q11EdgeS003G030082P05LogP6_exact : (q11EdgeS003G030082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P05LogP6 := by
  have hBridge1 : q11EdgeS003G030082P05LogP6 = N3.frac (15598209460431346261619518505599413303466083229229208011577358167222335739430840118707641630149155045931089901561796665191650390625) (6594402237150463398013178964131521542250385331117507433995138006709775617973560150865053647803063601198525123787597008711349246093343098230895201) := rfl
  have hBridge2 : q11EdgeS003G030082P05LogP5 = N3.frac (3120534271661197528724711912457103008667158302531688368738929894227239084504624101837067803921604156494140625) (4815553311268301070850087335527643944931670576733017563542862151598937160217957045925732501515594084535383189894554146001) := rfl
  have hBridge3 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hInt4 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge8 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge10 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge9.trans hBridge8
  have hInt11 : (4815553311268301070850087335527643944931670576733017563542862151598937160217957045925732501515594084535383189894554146001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6594402237150463398013178964131521542250385331117507433995138006709775617973560150865053647803063601198525123787597008711349246093343098230895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3120534271661197528724711912457103008667158302531688368738929894227239084504624101837067803921604156494140625 : Int) * (4998570149376290580625 : Int) * (6594402237150463398013178964131521542250385331117507433995138006709775617973560150865053647803063601198525123787597008711349246093343098230895201 : Int) = (15598209460431346261619518505599413303466083229229208011577358167222335739430840118707641630149155045931089901561796665191650390625 : Int) * 4815553311268301070850087335527643944931670576733017563542862151598937160217957045925732501515594084535383189894554146001 * 1369396580392888693549201 := rfl
  have hBridge15 : (q11EdgeS003G030082P05LogP5 * (q11EdgeS003G030082P05LogY ^ 2)) = N3.frac (15598209460431346261619518505599413303466083229229208011577358167222335739430840118707641630149155045931089901561796665191650390625) (6594402237150463398013178964131521542250385331117507433995138006709775617973560150865053647803063601198525123787597008711349246093343098230895201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6594402237150463398013178964131521542250385331117507433995138006709775617973560150865053647803063601198525123787597008711349246093343098230895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6594402237150463398013178964131521542250385331117507433995138006709775617973560150865053647803063601198525123787597008711349246093343098230895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15598209460431346261619518505599413303466083229229208011577358167222335739430840118707641630149155045931089901561796665191650390625 : Int) * 6594402237150463398013178964131521542250385331117507433995138006709775617973560150865053647803063601198525123787597008711349246093343098230895201 = (15598209460431346261619518505599413303466083229229208011577358167222335739430840118707641630149155045931089901561796665191650390625 : Int) * 6594402237150463398013178964131521542250385331117507433995138006709775617973560150865053647803063601198525123787597008711349246093343098230895201 := rfl
  have hBridge19 : (q11EdgeS003G030082P05LogP5 * (q11EdgeS003G030082P05LogY ^ 2)) = q11EdgeS003G030082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P05LogY ^ 2) 5 q11EdgeS003G030082P05LogP5 q11EdgeS003G030082P05LogP6 q11EdgeS003G030082P05LogP5_exact hBridge19
def q11EdgeS003G030082P05LogPositive : QI := ⟨((895143511289 : Rat) / 1099511627776), ((895143511291 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G030082P05LogPositive_exact : logPos q11EdgeS003G030082P05LogArgument q11EdgeS003G030082P05LogK = q11EdgeS003G030082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082P05LogArgument q11EdgeS003G030082P05LogK q11EdgeS003G030082P05LogDown q11EdgeS003G030082P05LogUp q11EdgeS003G030082P05LogY q11EdgeS003G030082P05LogH0 q11EdgeS003G030082P05LogP6 q11EdgeS003G030082P05LogPositive
    q11EdgeS003G030082P05LogDown_exact q11EdgeS003G030082P05LogUp_exact q11EdgeS003G030082P05LogY_exact q11EdgeS003G030082P05LogH0_exact q11EdgeS003G030082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P05LogDown = N3.frac (620456380713) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G030082P05LogUp = N3.frac (1240912761427) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082P05LogY = N3.frac (70700566825) (1170212194601) := rfl
  have hBridge7 : q11EdgeS003G030082P05LogH0 = N3.frac (477321116583159565687377670504423864215116716218716996775568816050868179959447018986002862604599711523781730437126403114724) (476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099) := rfl
  have hBridge8 : q11EdgeS003G030082P05LogP6 = N3.frac (15598209460431346261619518505599413303466083229229208011577358167222335739430840118707641630149155045931089901561796665191650390625) (6594402237150463398013178964131521542250385331117507433995138006709775617973560150865053647803063601198525123787597008711349246093343098230895201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (620456380713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620456380712 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1170212194601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170212194600 rfl
  have hInt15 : (0 : Int) * 1170212194601 ≤ (70700566825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70700566825 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G030082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70700566825 : Int) * (477321116583159565687377670504423864215116716218716996775568816050868179959447018986002862604599711523781730437126403114724 : Int) * (557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499 : Int) = (33746873499971288543518422052510850870065585570195962346294412606590538356489009755866939127217795456962852809484191724384432303431300 : Int) * 1170212194601 * 476739777815561806014158646217236750548235387096568738790743353008294778861577747546647517650043814369002935799560860454099 := rfl
  have hBridge21 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogH0) = N3.frac (33746873499971288543518422052510850870065585570195962346294412606590538356489009755866939127217795456962852809484191724384432303431300) (557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (33746873499971288543518422052510850870065585570195962346294412606590538356489009755866939127217795456962852809484191724384432303431300 : Int) * (557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499 : Int) = (67493746999942577087036844105021701740131171140391924692588825213181076712978019511733878254435590913925705618968383448768864606862600 : Int) * 1 * 557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogH0)) = N3.frac (67493746999942577087036844105021701740131171140391924692588825213181076712978019511733878254435590913925705618968383448768864606862600) (557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6594402237150463398013178964131521542250385331117507433995138006709775617973560150865053647803063601198525123787597008711349246093343098230895201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7716849914017587825633125898736915685958131562564916430148382599995711189189120804536875077793223579009708338991919084948290916206657852677632593783049009801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70700566825 : Int) * (15598209460431346261619518505599413303466083229229208011577358167222335739430840118707641630149155045931089901561796665191650390625 : Int) * (7716849914017587825633125898736915685958131562564916430148382599995711189189120804536875077793223579009708338991919084948290916206657852677632593783049009801 : Int) = (1102802250307573589694344700829455456942497821469131414264350384758662272578215899278580549710512271042136965930452476994444429874420166015625 : Int) * 1170212194601 * 6594402237150463398013178964131521542250385331117507433995138006709775617973560150865053647803063601198525123787597008711349246093343098230895201 := rfl
  have hBridge31 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogP6) = N3.frac (1102802250307573589694344700829455456942497821469131414264350384758662272578215899278580549710512271042136965930452476994444429874420166015625) (7716849914017587825633125898736915685958131562564916430148382599995711189189120804536875077793223579009708338991919084948290916206657852677632593783049009801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1170212194601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (70700566825 : Int) * (70700566825 : Int) * (1369396580392888693549201 : Int) = (4998570149376290580625 : Int) * 1170212194601 * 1170212194601 := rfl
  have hBridge36 : (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) = N3.frac (4998570149376290580625) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G030082P05LogY ^ 2) = (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogY) := pow_two q11EdgeS003G030082P05LogY
  have hBridge38 : (q11EdgeS003G030082P05LogY ^ 2) = N3.frac (4998570149376290580625) (1369396580392888693549201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1369396580392888693549201 - (4998570149376290580625 : Int) * 1) * (1369396580392888693549201 : Int) = (1364398010243512402968576 : Int) * 1 * 1369396580392888693549201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G030082P05LogY ^ 2)) = N3.frac (1364398010243512402968576) (1369396580392888693549201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7716849914017587825633125898736915685958131562564916430148382599995711189189120804536875077793223579009708338991919084948290916206657852677632593783049009801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1369396580392888693549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7688681875496301022619155117566921899863904587480738547781657777521750528899152799451935788765262198806343112511876519630086458647931996949216292340997554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1364398010243512402968576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1102802250307573589694344700829455456942497821469131414264350384758662272578215899278580549710512271042136965930452476994444429874420166015625 : Int) * 1369396580392888693549201 * (7688681875496301022619155117566921899863904587480738547781657777521750528899152799451935788765262198806343112511876519630086458647931996949216292340997554176 : Int) = (1102802250307573589694344700829455456942497821469131414264350384758662272578215899278580549710512271042136965930452476994444429874420166015625 : Int) * 7716849914017587825633125898736915685958131562564916430148382599995711189189120804536875077793223579009708338991919084948290916206657852677632593783049009801 * (1364398010243512402968576 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogP6) / ((1 : Rat) - (q11EdgeS003G030082P05LogY ^ 2))) = N3.frac (1102802250307573589694344700829455456942497821469131414264350384758662272578215899278580549710512271042136965930452476994444429874420166015625) (7688681875496301022619155117566921899863904587480738547781657777521750528899152799451935788765262198806343112511876519630086458647931996949216292340997554176) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7688681875496301022619155117566921899863904587480738547781657777521750528899152799451935788765262198806343112511876519630086458647931996949216292340997554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3844340937748150511309577558783460949931952293740369273890828888760875264449576399725967894382631099403171556255938259815043229323965998474608146170498777088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1102802250307573589694344700829455456942497821469131414264350384758662272578215899278580549710512271042136965930452476994444429874420166015625 : Int) * (3844340937748150511309577558783460949931952293740369273890828888760875264449576399725967894382631099403171556255938259815043229323965998474608146170498777088 : Int) = (1102802250307573589694344700829455456942497821469131414264350384758662272578215899278580549710512271042136965930452476994444429874420166015625 : Int) * 1 * 7688681875496301022619155117566921899863904587480738547781657777521750528899152799451935788765262198806343112511876519630086458647931996949216292340997554176 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogP6) / ((1 : Rat) - (q11EdgeS003G030082P05LogY ^ 2)))) = N3.frac (1102802250307573589694344700829455456942497821469131414264350384758662272578215899278580549710512271042136965930452476994444429874420166015625) (3844340937748150511309577558783460949931952293740369273890828888760875264449576399725967894382631099403171556255938259815043229323965998474608146170498777088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G030082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G030082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G030082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1240912761427 : Int) * 549755813888 - (620456380713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G030082P05LogUp - q11EdgeS003G030082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1240912761426 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (620456380713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1240912761426 : Int) = (1 : Int) * 1099511627776 * (620456380713 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G030082P05LogUp - q11EdgeS003G030082P05LogDown) / q11EdgeS003G030082P05LogDown) = N3.frac (1) (1240912761426) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3844340937748150511309577558783460949931952293740369273890828888760875264449576399725967894382631099403171556255938259815043229323965998474608146170498777088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (42287750315229655624405353146618070449251475231144062012799117776369627908945340396985646838208942093434887118815320857965475522563625983220689607875486547968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((67493746999942577087036844105021701740131171140391924692588825213181076712978019511733878254435590913925705618968383448768864606862600 : Int) * 3844340937748150511309577558783460949931952293740369273890828888760875264449576399725967894382631099403171556255938259815043229323965998474608146170498777088 - (1102802250307573589694344700829455456942497821469131414264350384758662272578215899278580549710512271042136965930452476994444429874420166015625 : Int) * 557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499) * (42287750315229655624405353146618070449251475231144062012799117776369627908945340396985646838208942093434887118815320857965475522563625983220689607875486547968 : Int) = (5116018561700026025238235572041775994220273109970673284454922777936318209585398266745917850891151047905322339713569167620239647290943889662974115568271031325 : Int) * 557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499 * 3844340937748150511309577558783460949931952293740369273890828888760875264449576399725967894382631099403171556255938259815043229323965998474608146170498777088 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogP6) / ((1 : Rat) - (q11EdgeS003G030082P05LogY ^ 2))))) = N3.frac (5116018561700026025238235572041775994220273109970673284454922777936318209585398266745917850891151047905322339713569167620239647290943889662974115568271031325) (42287750315229655624405353146618070449251475231144062012799117776369627908945340396985646838208942093434887118815320857965475522563625983220689607875486547968) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G030082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (42287750315229655624405353146618070449251475231144062012799117776369627908945340396985646838208942093434887118815320857965475522563625983220689607875486547968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (20164370687117412388041187833127055382371652236530333525085028541741193727944059561245749873260947272031253394515667370779741059572041503534645847261184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5116018561700026025238235572041775994220273109970673284454922777936318209585398266745917850891151047905322339713569167620239647290943889662974115568271031325 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 42287750315229655624405353146618070449251475231144062012799117776369627908945340396985646838208942093434887118815320857965475522563625983220689607875486547968) * (20164370687117412388041187833127055382371652236530333525085028541741193727944059561245749873260947272031253394515667370779741059572041503534645847261184000000000000000000000 : Int) = (16416384441816520838010813755295862134682882453016114014014448437582890629708325408693388360978180476990606631442722012139178287224082809015537143309803111960844824481660353 : Int) * 42287750315229655624405353146618070449251475231144062012799117776369627908945340396985646838208942093434887118815320857965475522563625983220689607875486547968 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogP6) / ((1 : Rat) - (q11EdgeS003G030082P05LogY ^ 2))))) + ((q11EdgeS003G030082P05LogK : Rat) * L2.lo)) = N3.frac (16416384441816520838010813755295862134682882453016114014014448437582890629708325408693388360978180476990606631442722012139178287224082809015537143309803111960844824481660353) (20164370687117412388041187833127055382371652236530333525085028541741193727944059561245749873260947272031253394515667370779741059572041503534645847261184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3844340937748150511309577558783460949931952293740369273890828888760875264449576399725967894382631099403171556255938259815043229323965998474608146170498777088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4698638923914406180489483682957563383250163914571562445866568641818847545438371155220627426467660232603876346535035650885052835840402887024521067541720727552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((67493746999942577087036844105021701740131171140391924692588825213181076712978019511733878254435590913925705618968383448768864606862600 : Int) * 3844340937748150511309577558783460949931952293740369273890828888760875264449576399725967894382631099403171556255938259815043229323965998474608146170498777088 + (1102802250307573589694344700829455456942497821469131414264350384758662272578215899278580549710512271042136965930452476994444429874420166015625 : Int) * 557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499) * (4698638923914406180489483682957563383250163914571562445866568641818847545438371155220627426467660232603876346535035650885052835840402887024521067541720727552 : Int) = (568446506855561142987526926517861029978187928665636224378555010980825780588206995257323841293437241853046218998170232737054457471715307493381261423547041675 : Int) * 557886701651141714825583629868451764853040522242204461337166498027989888528336880353948735249446654316555983530216023164055104216119499 * 3844340937748150511309577558783460949931952293740369273890828888760875264449576399725967894382631099403171556255938259815043229323965998474608146170498777088 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogP6) / ((1 : Rat) - (q11EdgeS003G030082P05LogY ^ 2))))) = N3.frac (568446506855561142987526926517861029978187928665636224378555010980825780588206995257323841293437241853046218998170232737054457471715307493381261423547041675) (4698638923914406180489483682957563383250163914571562445866568641818847545438371155220627426467660232603876346535035650885052835840402887024521067541720727552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4698638923914406180489483682957563383250163914571562445866568641818847545438371155220627426467660232603876346535035650885052835840402887024521067541720727552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1240912761426 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (42287750315229655624405353146618070449251475231144062012799117776369627908945340396985646838208942093434887118815320857965475522563625983220689607875486547968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((568446506855561142987526926517861029978187928665636224378555010980825780588206995257323841293437241853046218998170232737054457471715307493381261423547041675 : Int) * 1240912761426 + (1 : Int) * 4698638923914406180489483682957563383250163914571562445866568641818847545438371155220627426467660232603876346535035650885052835840402887024521067541720727552) * (42287750315229655624405353146618070449251475231144062012799117776369627908945340396985646838208942093434887118815320857965475522563625983220689607875486547968 : Int) = (5116018561734128226634799588313901128070684696475309717742184841083622980505767882668417931219827617173159057666358408313353476495994853525410623414346908643 : Int) * 4698638923914406180489483682957563383250163914571562445866568641818847545438371155220627426467660232603876346535035650885052835840402887024521067541720727552 * 1240912761426 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogP6) / ((1 : Rat) - (q11EdgeS003G030082P05LogY ^ 2))))) + ((q11EdgeS003G030082P05LogUp - q11EdgeS003G030082P05LogDown) / q11EdgeS003G030082P05LogDown)) = N3.frac (5116018561734128226634799588313901128070684696475309717742184841083622980505767882668417931219827617173159057666358408313353476495994853525410623414346908643) (42287750315229655624405353146618070449251475231144062012799117776369627908945340396985646838208942093434887118815320857965475522563625983220689607875486547968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G030082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (42287750315229655624405353146618070449251475231144062012799117776369627908945340396985646838208942093434887118815320857965475522563625983220689607875486547968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (20164370687117412388041187833127055382371652236530333525085028541741193727944059561245749873260947272031253394515667370779741059572041503534645847261184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5116018561734128226634799588313901128070684696475309717742184841083622980505767882668417931219827617173159057666358408313353476495994853525410623414346908643 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 42287750315229655624405353146618070449251475231144062012799117776369627908945340396985646838208942093434887118815320857965475522563625983220689607875486547968) * (20164370687117412388041187833127055382371652236530333525085028541741193727944059561245749873260947272031253394515667370779741059572041503534645847261184000000000000000000000 : Int) = (16416384441832782034833386352125922516321798916701747913577529005123273412135716810794366119499080206559480210845167892450452203623021123796917788760700091913285415153140287 : Int) * 42287750315229655624405353146618070449251475231144062012799117776369627908945340396985646838208942093434887118815320857965475522563625983220689607875486547968 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogP6) / ((1 : Rat) - (q11EdgeS003G030082P05LogY ^ 2))))) + ((q11EdgeS003G030082P05LogUp - q11EdgeS003G030082P05LogDown) / q11EdgeS003G030082P05LogDown)) + ((q11EdgeS003G030082P05LogK : Rat) * L2.hi)) = N3.frac (16416384441832782034833386352125922516321798916701747913577529005123273412135716810794366119499080206559480210845167892450452203623021123796917788760700091913285415153140287) (20164370687117412388041187833127055382371652236530333525085028541741193727944059561245749873260947272031253394515667370779741059572041503534645847261184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (20164370687117412388041187833127055382371652236530333525085028541741193727944059561245749873260947272031253394515667370779741059572041503534645847261184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (895143511289 : Int) * 20164370687117412388041187833127055382371652236530333525085028541741193727944059561245749873260947272031253394515667370779741059572041503534645847261184000000000000000000000 ≤ (16416384441816520838010813755295862134682882453016114014014448437582890629708325408693388360978180476990606631442722012139178287224082809015537143309803111960844824481660353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19017866087277976275986968341130936095242654304146066850588555671749259589094609489420822230303984284832517072469860557304398681249984135091978254632692141975390186192764928 rfl
  have hInt114 : (16416384441816520838010813755295862134682882453016114014014448437582890629708325408693388360978180476990606631442722012139178287224082809015537143309803111960844824481660353 : Int) * 1099511627776 < ((895143511289 : Int)+1) * 20164370687117412388041187833127055382371652236530333525085028541741193727944059561245749873260947272031253394515667370779741059572041503534645847261184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1146504599839436112054219491996119287128997932384266674496472869991934138849450071824927642956962987198736322045806813475342378322057368442667592628491858024609813807235071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogP6) / ((1 : Rat) - (q11EdgeS003G030082P05LogY ^ 2))))) + ((q11EdgeS003G030082P05LogK : Rat) * L2.lo))) = N3.frac (895143511289) 1099511627776 := root129_rdn_cert (895143511289 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (20164370687117412388041187833127055382371652236530333525085028541741193727944059561245749873260947272031253394515667370779741059572041503534645847261184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((895143511291 : Int)-1) * 20164370687117412388041187833127055382371652236530333525085028541741193727944059561245749873260947272031253394515667370779741059572041503534645847261184000000000000000000000 < (16416384441832782034833386352125922516321798916701747913577529005123273412135716810794366119499080206559480210845167892450452203623021123796917788760700091913285415153140287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16732870388133278888496848372176704368747923322624943334863708850873234914663551520661388131393425004344118934748246570531864305168057687934600314161901055109213277453811711 rfl
  have hInt118 : (16416384441832782034833386352125922516321798916701747913577529005123273412135716810794366119499080206559480210845167892450452203623021123796917788760700091913285415153140287 : Int) * 1099511627776 ≤ (895143511291 : Int) * 20164370687117412388041187833127055382371652236530333525085028541741193727944059561245749873260947272031253394515667370779741059572041503534645847261184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3431500298984133499544339460950351013623728913905390190221319690867958813280508040584361741867522267687134459767420800247876754403983815600045533099282944890786722546188288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogP6) / ((1 : Rat) - (q11EdgeS003G030082P05LogY ^ 2))))) + ((q11EdgeS003G030082P05LogUp - q11EdgeS003G030082P05LogDown) / q11EdgeS003G030082P05LogDown)) + ((q11EdgeS003G030082P05LogK : Rat) * L2.hi))) = N3.frac (895143511291) 1099511627776 := root129_rup_cert (895143511291 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G030082P05LogPositive.lo = N3.frac (895143511289) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G030082P05LogPositive.hi = N3.frac (895143511291) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (895143511289 : Int) * 1099511627776 = (895143511289 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogP6) / ((1 : Rat) - (q11EdgeS003G030082P05LogY ^ 2))))) + ((q11EdgeS003G030082P05LogK : Rat) * L2.lo))) = q11EdgeS003G030082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (895143511291 : Int) * 1099511627776 = (895143511291 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P05LogY * q11EdgeS003G030082P05LogP6) / ((1 : Rat) - (q11EdgeS003G030082P05LogY ^ 2))))) + ((q11EdgeS003G030082P05LogUp - q11EdgeS003G030082P05LogDown) / q11EdgeS003G030082P05LogDown)) + ((q11EdgeS003G030082P05LogK : Rat) * L2.hi))) = q11EdgeS003G030082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G030082P05LogValue : QI := ⟨((895143511289 : Rat) / 1099511627776), ((895143511291 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G030082P05LogValue_exact : logI q11EdgeS003G030082P05LogArgument = q11EdgeS003G030082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082P05LogArgument q11EdgeS003G030082P05LogK q11EdgeS003G030082P05LogPositive q11EdgeS003G030082P05LogValue q11EdgeS003G030082P05LogK_exact q11EdgeS003G030082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P05LogArgument = N3.frac (56391264432142977879347464057766809) (24982759818216795727778758506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24982759818216795727778758506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24982759818216795727778758506249999 rfl
  have hInt7 : (0 : Int) * 24982759818216795727778758506250000 < (56391264432142977879347464057766809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56391264432142977879347464057766808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P05LogPositive.lo = N3.frac (895143511289) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G030082P05LogPositive.hi = N3.frac (895143511291) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G030082P05LogValue.lo = N3.frac (895143511289) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G030082P05LogValue.hi = N3.frac (895143511291) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (895143511289 : Int) * 1099511627776 = (895143511289 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G030082P05LogPositive.lo = q11EdgeS003G030082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (895143511291 : Int) * 1099511627776 = (895143511291 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G030082P05LogPositive.hi = q11EdgeS003G030082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082P05AtanMagnitude : Rat := ((17543365388636081 : Rat) / 5089838085937500)
def q11EdgeS003G030082P05AtanReduced : Rat := ((5089838085937500 : Rat) / 17543365388636081)
def q11EdgeS003G030082P05AtanRatio : Rat := ((2815986955113919 : Rat) / 75263299640481824)
def q11EdgeS003G030082P05AtanDown : Rat := ((41138382393 : Rat) / 1099511627776)
def q11EdgeS003G030082P05AtanUp : Rat := ((20569191197 : Rat) / 549755813888)
def q11EdgeS003G030082P05AtanIndex : Nat := 1
theorem q11EdgeS003G030082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082P05AtanArgument = q11EdgeS003G030082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082P05AtanArgument = N3.frac (17543365388636081) (5089838085937500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5089838085937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5089838085937499 rfl
  have hInt5 : (0 : Int) * 5089838085937500 ≤ (17543365388636081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17543365388636081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082P05AtanMagnitude = N3.frac (17543365388636081) (5089838085937500) := rfl
  have hInt8 : (5089838085937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5089838085937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (17543365388636081 : Int) * 5089838085937500 = (17543365388636081 : Int) * 5089838085937500 := rfl
  have hBridge11 : q11EdgeS003G030082P05AtanArgument = q11EdgeS003G030082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082P05AtanMagnitude = q11EdgeS003G030082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G030082P05AtanMagnitude = N3.frac (17543365388636081) (5089838085937500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5089838085937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5089838085937499 rfl
  have hInt5 : (1 : Int) * 5089838085937500 < (17543365388636081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12453527302698580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5089838085937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17543365388636081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (17543365388636081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5089838085937500 * (17543365388636081 : Int) = (5089838085937500 : Int) * 1 * (17543365388636081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082P05AtanMagnitude) = N3.frac (5089838085937500) (17543365388636081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082P05AtanReduced = N3.frac (5089838085937500) (17543365388636081) := rfl
  have hInt14 : (17543365388636081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17543365388636081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5089838085937500 : Int) * 17543365388636081 = (5089838085937500 : Int) * 17543365388636081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082P05AtanMagnitude) = q11EdgeS003G030082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082P05AtanIndex_exact : atIdx q11EdgeS003G030082P05AtanReduced = q11EdgeS003G030082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G030082P05AtanReduced = N3.frac (5089838085937500) (17543365388636081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (17543365388636081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17543365388636080 rfl
  have hInt12 : (1 : Int) * 17543365388636081 ≤ (5089838085937500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23175339298863919 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (17543365388636081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17543365388636080 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5089838085937500 : Int) * 8 < (3 : Int) * 17543365388636081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11911391478408242 rfl
  have hBridge25 : q11EdgeS003G030082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G030082P05AtanIndex]
theorem q11EdgeS003G030082P05AtanRatio_exact : (q11EdgeS003G030082P05AtanReduced - (q11EdgeS003G030082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082P05AtanReduced * ((q11EdgeS003G030082P05AtanIndex : Rat) / 4)) = q11EdgeS003G030082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G030082P05AtanReduced = N3.frac (5089838085937500) (17543365388636081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G030082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G030082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (17543365388636081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70173461554544324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5089838085937500 : Int) * 4 - (1 : Int) * 17543365388636081) * (70173461554544324 : Int) = (2815986955113919 : Int) * 17543365388636081 * 4 := rfl
  have hBridge16 : (q11EdgeS003G030082P05AtanReduced - ((q11EdgeS003G030082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2815986955113919) (70173461554544324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (17543365388636081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17543365388636081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5089838085937500 : Int) * (1 : Int) * (17543365388636081 : Int) = (1272459521484375 : Int) * 17543365388636081 * 4 := rfl
  have hBridge22 : (q11EdgeS003G030082P05AtanReduced * ((q11EdgeS003G030082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1272459521484375) (17543365388636081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17543365388636081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17543365388636081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 17543365388636081 + (1272459521484375 : Int) * 1) * (17543365388636081 : Int) = (18815824910120456 : Int) * 1 * 17543365388636081 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082P05AtanReduced * ((q11EdgeS003G030082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18815824910120456) (17543365388636081) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (70173461554544324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (17543365388636081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75263299640481824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18815824910120456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2815986955113919 : Int) * 17543365388636081 * (75263299640481824 : Int) = (2815986955113919 : Int) * 70173461554544324 * (18815824910120456 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P05AtanReduced - ((q11EdgeS003G030082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P05AtanReduced * ((q11EdgeS003G030082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2815986955113919) (75263299640481824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082P05AtanRatio = N3.frac (2815986955113919) (75263299640481824) := rfl
  have hInt35 : (75263299640481824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (75263299640481824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2815986955113919 : Int) * 75263299640481824 = (2815986955113919 : Int) * 75263299640481824 := rfl
  have hBridge38 : ((q11EdgeS003G030082P05AtanReduced - ((q11EdgeS003G030082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P05AtanReduced * ((q11EdgeS003G030082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082P05AtanDown_exact : rdn q11EdgeS003G030082P05AtanRatio = q11EdgeS003G030082P05AtanDown := by
  have hBridge1 : q11EdgeS003G030082P05AtanRatio = N3.frac (2815986955113919) (75263299640481824) := rfl
  have hInt2 : 0 < (75263299640481824 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41138382393 : Int) * 75263299640481824 ≤ (2815986955113919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44206228726489312 rfl
  have hInt4 : (2815986955113919 : Int) * 1099511627776 < ((41138382393 : Int)+1) * 75263299640481824 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31057070913992511 rfl
  have hBridge5 : (rdn q11EdgeS003G030082P05AtanRatio) = N3.frac (41138382393) 1099511627776 := root129_rdn_cert (41138382393 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41138382393 : Int) * 1099511627776 = (41138382393 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082P05AtanRatio) = q11EdgeS003G030082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082P05AtanUp_exact : rup q11EdgeS003G030082P05AtanRatio = q11EdgeS003G030082P05AtanUp := by
  have hBridge1 : q11EdgeS003G030082P05AtanRatio = N3.frac (2815986955113919) (75263299640481824) := rfl
  have hInt2 : 0 < (75263299640481824 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41138382394 : Int)-1) * 75263299640481824 < (2815986955113919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44206228726489311 rfl
  have hInt4 : (2815986955113919 : Int) * 1099511627776 ≤ (41138382394 : Int) * 75263299640481824 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31057070913992512 rfl
  have hBridge5 : (rup q11EdgeS003G030082P05AtanRatio) = N3.frac (41138382394) 1099511627776 := root129_rup_cert (41138382394 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P05AtanUp = N3.frac (20569191197) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41138382394 : Int) * 549755813888 = (20569191197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082P05AtanRatio) = q11EdgeS003G030082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082P05AtanH0 : Rat := ((993702683636740568127608653341267853023439317955669437875152881964255377706431487132201145965456893540508472259714807460237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G030082P05AtanH1 : Rat := ((821664973455492306521829123201502987018929088524400744644074272550686421411385298808073358088963881 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G030082P05AtanH2 : Rat := ((135911335132839024069429052718653594910748027171499213100462911444992413357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G030082P05AtanH3 : Rat := ((16059033858423535414676870837234132824834067196071 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G030082P05AtanH4 : Rat := ((13282952717207706690109895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G030082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P05AtanP1 : Rat := ((1692366505912692406449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G030082P05AtanP2 : Rat := ((2864104390335135141917274610279666616789601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G030082P05AtanP3 : Rat := ((4847114339640674767165337541596340960561108922085656243408536849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G030082P05AtanP4 : Rat := ((8203093958736996162529394019622976363312072813662046070707096835207761535943901739201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G030082P05AtanP5 : Rat := ((13882641460621245975305205453021868876143466316685895412107075542187885357007056727558197951522757088507249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G030082P05AtanP6 : Rat := ((23494517421550254622535652120575625910642082692545647400527610327235826941238002363335704740266474505914196068391698970990848801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G030082P05AtanH6_exact : hsum (-q11EdgeS003G030082P05AtanDown ^ 2) 6 0 = q11EdgeS003G030082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge8 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (-1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082P05AtanH5_exact : hsum (-q11EdgeS003G030082P05AtanDown ^ 2) 5 1 = q11EdgeS003G030082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge8 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (-1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1692366505912692406449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH6)) = q11EdgeS003G030082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P05AtanDown ^ 2) 5 0 q11EdgeS003G030082P05AtanH6 q11EdgeS003G030082P05AtanH5 q11EdgeS003G030082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_da670c982a649e20 : q11EdgeS003G030082P05AtanH4 = N3.frac (13282952717207706690109895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanH4_exact : hsum (-q11EdgeS003G030082P05AtanDown ^ 2) 4 2 = q11EdgeS003G030082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge8 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (-1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P05AtanH4 = N3.frac (13282952717207706690109895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da670c982a649e20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1692366505912692406449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1692366505912692406449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH5) = N3.frac (-1692366505912692406449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1692366505912692406449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282952717207706690109895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH5)) = N3.frac (13282952717207706690109895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282952717207706690109895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282952717207706690109895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH5)) = q11EdgeS003G030082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P05AtanDown ^ 2) 4 1 q11EdgeS003G030082P05AtanH5 q11EdgeS003G030082P05AtanH4 q11EdgeS003G030082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f78c29a31140f90e : q11EdgeS003G030082P05AtanH3 = N3.frac (16059033858423535414676870837234132824834067196071) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanH3_exact : hsum (-q11EdgeS003G030082P05AtanDown ^ 2) 3 3 = q11EdgeS003G030082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge8 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (-1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P05AtanH3 = N3.frac (16059033858423535414676870837234132824834067196071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f78c29a31140f90e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P05AtanH4 = N3.frac (13282952717207706690109895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da670c982a649e20
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1692366505912692406449 : Int) * (13282952717207706690109895 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2497736030913812223380331806425770197312968095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH4) = N3.frac (-2497736030913812223380331806425770197312968095) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2497736030913812223380331806425770197312968095 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16059033858423535414676870837234132824834067196071 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH4)) = N3.frac (16059033858423535414676870837234132824834067196071) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16059033858423535414676870837234132824834067196071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16059033858423535414676870837234132824834067196071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH4)) = q11EdgeS003G030082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P05AtanDown ^ 2) 3 2 q11EdgeS003G030082P05AtanH4 q11EdgeS003G030082P05AtanH3 q11EdgeS003G030082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6c7ae5e691a0ce59 : q11EdgeS003G030082P05AtanH2 = N3.frac (135911335132839024069429052718653594910748027171499213100462911444992413357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanH2_exact : hsum (-q11EdgeS003G030082P05AtanDown ^ 2) 2 4 = q11EdgeS003G030082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge8 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (-1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P05AtanH2 = N3.frac (135911335132839024069429052718653594910748027171499213100462911444992413357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c7ae5e691a0ce59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P05AtanH3 = N3.frac (16059033858423535414676870837234132824834067196071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f78c29a31140f90e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1692366505912692406449 : Int) * (16059033858423535414676870837234132824834067196071 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-27177771019313861696970967710226161593646577584689334980153210907861879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH3) = N3.frac (-27177771019313861696970967710226161593646577584689334980153210907861879) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-27177771019313861696970967710226161593646577584689334980153210907861879 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135911335132839024069429052718653594910748027171499213100462911444992413357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH3)) = N3.frac (135911335132839024069429052718653594910748027171499213100462911444992413357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135911335132839024069429052718653594910748027171499213100462911444992413357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135911335132839024069429052718653594910748027171499213100462911444992413357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH3)) = q11EdgeS003G030082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P05AtanDown ^ 2) 2 3 q11EdgeS003G030082P05AtanH3 q11EdgeS003G030082P05AtanH2 q11EdgeS003G030082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_96e2dab090e0f4db : q11EdgeS003G030082P05AtanH1 = N3.frac (821664973455492306521829123201502987018929088524400744644074272550686421411385298808073358088963881) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanH1_exact : hsum (-q11EdgeS003G030082P05AtanDown ^ 2) 1 5 = q11EdgeS003G030082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge8 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (-1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P05AtanH1 = N3.frac (821664973455492306521829123201502987018929088524400744644074272550686421411385298808073358088963881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96e2dab090e0f4db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P05AtanH2 = N3.frac (135911335132839024069429052718653594910748027171499213100462911444992413357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c7ae5e691a0ce59
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1692366505912692406449 : Int) * (135911335132839024069429052718653594910748027171499213100462911444992413357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-230011791352691733418077891258192367704050860970190595178915486956057671387104316922348460539293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH2) = N3.frac (-230011791352691733418077891258192367704050860970190595178915486956057671387104316922348460539293) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-230011791352691733418077891258192367704050860970190595178915486956057671387104316922348460539293 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821664973455492306521829123201502987018929088524400744644074272550686421411385298808073358088963881 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH2)) = N3.frac (821664973455492306521829123201502987018929088524400744644074272550686421411385298808073358088963881) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821664973455492306521829123201502987018929088524400744644074272550686421411385298808073358088963881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821664973455492306521829123201502987018929088524400744644074272550686421411385298808073358088963881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH2)) = q11EdgeS003G030082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P05AtanDown ^ 2) 1 4 q11EdgeS003G030082P05AtanH2 q11EdgeS003G030082P05AtanH1 q11EdgeS003G030082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_250c77a00fa0c417 : q11EdgeS003G030082P05AtanH0 = N3.frac (993702683636740568127608653341267853023439317955669437875152881964255377706431487132201145965456893540508472259714807460237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanH0_exact : hsum (-q11EdgeS003G030082P05AtanDown ^ 2) 0 6 = q11EdgeS003G030082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge8 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (-1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P05AtanH0 = N3.frac (993702683636740568127608653341267853023439317955669437875152881964255377706431487132201145965456893540508472259714807460237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_250c77a00fa0c417
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P05AtanH1 = N3.frac (821664973455492306521829123201502987018929088524400744644074272550686421411385298808073358088963881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96e2dab090e0f4db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1692366505912692406449 : Int) * (821664973455492306521829123201502987018929088524400744644074272550686421411385298808073358088963881 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-463519426719238889920227879891718593497412283581614564650970303893956770052372800212315047396171562314248949792977489523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH1) = N3.frac (-463519426719238889920227879891718593497412283581614564650970303893956770052372800212315047396171562314248949792977489523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-463519426719238889920227879891718593497412283581614564650970303893956770052372800212315047396171562314248949792977489523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993702683636740568127608653341267853023439317955669437875152881964255377706431487132201145965456893540508472259714807460237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH1)) = N3.frac (993702683636740568127608653341267853023439317955669437875152881964255377706431487132201145965456893540508472259714807460237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993702683636740568127608653341267853023439317955669437875152881964255377706431487132201145965456893540508472259714807460237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993702683636740568127608653341267853023439317955669437875152881964255377706431487132201145965456893540508472259714807460237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P05AtanDown ^ 2)) * q11EdgeS003G030082P05AtanH1)) = q11EdgeS003G030082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P05AtanDown ^ 2) 0 5 q11EdgeS003G030082P05AtanH1 q11EdgeS003G030082P05AtanH0 q11EdgeS003G030082P05AtanH1_exact hBridge33
theorem q11EdgeS003G030082P05AtanP0_exact : (q11EdgeS003G030082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G030082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_640595c4db6d8bbc : q11EdgeS003G030082P05AtanP1 = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanP1_exact : (q11EdgeS003G030082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G030082P05AtanP1 = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_640595c4db6d8bbc
  have hBridge2 : q11EdgeS003G030082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge10 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1692366505912692406449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P05AtanP0 * (q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1692366505912692406449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1692366505912692406449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P05AtanP0 * (q11EdgeS003G030082P05AtanDown ^ 2)) = q11EdgeS003G030082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P05AtanDown ^ 2) 0 q11EdgeS003G030082P05AtanP0 q11EdgeS003G030082P05AtanP1 q11EdgeS003G030082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_861d944c91a73e80 : q11EdgeS003G030082P05AtanP2 = N3.frac (2864104390335135141917274610279666616789601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanP2_exact : (q11EdgeS003G030082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G030082P05AtanP2 = N3.frac (2864104390335135141917274610279666616789601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_861d944c91a73e80
  have hBridge2 : q11EdgeS003G030082P05AtanP1 = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_640595c4db6d8bbc
  have hBridge3 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge10 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1692366505912692406449 : Int) * (1692366505912692406449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2864104390335135141917274610279666616789601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P05AtanP1 * (q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (2864104390335135141917274610279666616789601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2864104390335135141917274610279666616789601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2864104390335135141917274610279666616789601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P05AtanP1 * (q11EdgeS003G030082P05AtanDown ^ 2)) = q11EdgeS003G030082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P05AtanDown ^ 2) 1 q11EdgeS003G030082P05AtanP1 q11EdgeS003G030082P05AtanP2 q11EdgeS003G030082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bda43cda87bb2dcf : q11EdgeS003G030082P05AtanP3 = N3.frac (4847114339640674767165337541596340960561108922085656243408536849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanP3_exact : (q11EdgeS003G030082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G030082P05AtanP3 = N3.frac (4847114339640674767165337541596340960561108922085656243408536849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bda43cda87bb2dcf
  have hBridge2 : q11EdgeS003G030082P05AtanP2 = N3.frac (2864104390335135141917274610279666616789601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_861d944c91a73e80
  have hBridge3 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge10 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2864104390335135141917274610279666616789601 : Int) * (1692366505912692406449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4847114339640674767165337541596340960561108922085656243408536849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P05AtanP2 * (q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (4847114339640674767165337541596340960561108922085656243408536849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4847114339640674767165337541596340960561108922085656243408536849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4847114339640674767165337541596340960561108922085656243408536849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P05AtanP2 * (q11EdgeS003G030082P05AtanDown ^ 2)) = q11EdgeS003G030082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P05AtanDown ^ 2) 2 q11EdgeS003G030082P05AtanP2 q11EdgeS003G030082P05AtanP3 q11EdgeS003G030082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8b545f3ae9132623 : q11EdgeS003G030082P05AtanP4 = N3.frac (8203093958736996162529394019622976363312072813662046070707096835207761535943901739201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanP4_exact : (q11EdgeS003G030082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G030082P05AtanP4 = N3.frac (8203093958736996162529394019622976363312072813662046070707096835207761535943901739201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8b545f3ae9132623
  have hBridge2 : q11EdgeS003G030082P05AtanP3 = N3.frac (4847114339640674767165337541596340960561108922085656243408536849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bda43cda87bb2dcf
  have hBridge3 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge10 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4847114339640674767165337541596340960561108922085656243408536849 : Int) * (1692366505912692406449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8203093958736996162529394019622976363312072813662046070707096835207761535943901739201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P05AtanP3 * (q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (8203093958736996162529394019622976363312072813662046070707096835207761535943901739201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8203093958736996162529394019622976363312072813662046070707096835207761535943901739201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8203093958736996162529394019622976363312072813662046070707096835207761535943901739201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P05AtanP3 * (q11EdgeS003G030082P05AtanDown ^ 2)) = q11EdgeS003G030082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P05AtanDown ^ 2) 3 q11EdgeS003G030082P05AtanP3 q11EdgeS003G030082P05AtanP4 q11EdgeS003G030082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a80a4463f911ce8 : q11EdgeS003G030082P05AtanP5 = N3.frac (13882641460621245975305205453021868876143466316685895412107075542187885357007056727558197951522757088507249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanP5_exact : (q11EdgeS003G030082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G030082P05AtanP5 = N3.frac (13882641460621245975305205453021868876143466316685895412107075542187885357007056727558197951522757088507249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a80a4463f911ce8
  have hBridge2 : q11EdgeS003G030082P05AtanP4 = N3.frac (8203093958736996162529394019622976363312072813662046070707096835207761535943901739201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8b545f3ae9132623
  have hBridge3 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge10 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8203093958736996162529394019622976363312072813662046070707096835207761535943901739201 : Int) * (1692366505912692406449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13882641460621245975305205453021868876143466316685895412107075542187885357007056727558197951522757088507249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P05AtanP4 * (q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (13882641460621245975305205453021868876143466316685895412107075542187885357007056727558197951522757088507249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13882641460621245975305205453021868876143466316685895412107075542187885357007056727558197951522757088507249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13882641460621245975305205453021868876143466316685895412107075542187885357007056727558197951522757088507249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P05AtanP4 * (q11EdgeS003G030082P05AtanDown ^ 2)) = q11EdgeS003G030082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P05AtanDown ^ 2) 4 q11EdgeS003G030082P05AtanP4 q11EdgeS003G030082P05AtanP5 q11EdgeS003G030082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_173552cdee7dcd1c : q11EdgeS003G030082P05AtanP6 = N3.frac (23494517421550254622535652120575625910642082692545647400527610327235826941238002363335704740266474505914196068391698970990848801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanP6_exact : (q11EdgeS003G030082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G030082P05AtanP6 = N3.frac (23494517421550254622535652120575625910642082692545647400527610327235826941238002363335704740266474505914196068391698970990848801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_173552cdee7dcd1c
  have hBridge2 : q11EdgeS003G030082P05AtanP5 = N3.frac (13882641460621245975305205453021868876143466316685895412107075542187885357007056727558197951522757088507249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a80a4463f911ce8
  have hBridge3 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41138382393 : Int) * (41138382393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1692366505912692406449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P05AtanDown ^ 2) = (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanDown) := pow_two q11EdgeS003G030082P05AtanDown
  have hBridge10 : (q11EdgeS003G030082P05AtanDown ^ 2) = N3.frac (1692366505912692406449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13882641460621245975305205453021868876143466316685895412107075542187885357007056727558197951522757088507249 : Int) * (1692366505912692406449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (23494517421550254622535652120575625910642082692545647400527610327235826941238002363335704740266474505914196068391698970990848801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P05AtanP5 * (q11EdgeS003G030082P05AtanDown ^ 2)) = N3.frac (23494517421550254622535652120575625910642082692545647400527610327235826941238002363335704740266474505914196068391698970990848801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23494517421550254622535652120575625910642082692545647400527610327235826941238002363335704740266474505914196068391698970990848801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (23494517421550254622535652120575625910642082692545647400527610327235826941238002363335704740266474505914196068391698970990848801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P05AtanP5 * (q11EdgeS003G030082P05AtanDown ^ 2)) = q11EdgeS003G030082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P05AtanDown ^ 2) 5 q11EdgeS003G030082P05AtanP5 q11EdgeS003G030082P05AtanP6 q11EdgeS003G030082P05AtanP5_exact hBridge19
def q11EdgeS003G030082P05AtanSeries : QI := ⟨((642460866142595647343931974934067643073463769110428717604943570865219712431934778687208773507727647350888180897605759833942475173724569060641541625270166731303 : Rat) / (5005 * 2 ^ 520)), ((642460866158219999582488876258718297425436966273833761639212642867449610910261237209170650213059550572404255582383922789763747510995953616102316594199490872793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G030082P05AtanShifted : QI := ⟨((462626225668352938395764807969221747664761626712368303016957044606161795293588048264218654005786613081144987710812151754641487401814514519224221629279767015683987317658958711 : Rat) / (477313995361328125 * 2 ^ 520)), ((462626225669842992743081093447203730465765808637455985463122376988311219088558155164928332687945767187513003542405545366881576854156142236236299963980151722540899264107955337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G030082P05AtanPositive : QI := ⟨((2110859660825767777253915420760062764748615615132758076524408992641979575820853139569361217056486160755451088235133687345366113752480757253441896922532619848957425150574934903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2110859660827257831609423366234304842579327804274156825848996471744351769251505183118731470564148012935414487472772656110876297131851604048154541441739082751930291737316344969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G030082P05AtanValue : QI := ⟨((1416632735453 : Rat) / 1099511627776), ((1416632735455 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_657a0c1cf96a034a : q11EdgeS003G030082P05AtanSeries.lo = N3.frac (642460866142595647343931974934067643073463769110428717604943570865219712431934778687208773507727647350888180897605759833942475173724569060641541625270166731303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50f73d72935d5840 : q11EdgeS003G030082P05AtanSeries.hi = N3.frac (642460866158219999582488876258718297425436966273833761639212642867449610910261237209170650213059550572404255582383922789763747510995953616102316594199490872793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanSeries_exact : atser q11EdgeS003G030082P05AtanRatio = q11EdgeS003G030082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082P05AtanRatio q11EdgeS003G030082P05AtanDown q11EdgeS003G030082P05AtanUp q11EdgeS003G030082P05AtanH0 q11EdgeS003G030082P05AtanP6 q11EdgeS003G030082P05AtanSeries
    q11EdgeS003G030082P05AtanDown_exact q11EdgeS003G030082P05AtanUp_exact q11EdgeS003G030082P05AtanH0_exact q11EdgeS003G030082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P05AtanDown = N3.frac (41138382393) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082P05AtanUp = N3.frac (20569191197) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G030082P05AtanH0 = N3.frac (993702683636740568127608653341267853023439317955669437875152881964255377706431487132201145965456893540508472259714807460237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_250c77a00fa0c417
  have hBridge7 : q11EdgeS003G030082P05AtanP6 = N3.frac (23494517421550254622535652120575625910642082692545647400527610327235826941238002363335704740266474505914196068391698970990848801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_173552cdee7dcd1c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41138382393 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41138382393 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G030082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (41138382393 : Int) * (993702683636740568127608653341267853023439317955669437875152881964255377706431487132201145965456893540508472259714807460237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (40879320984398537395769632801808854065116367854091440357611396651581530685593825813100149686519774855427329167476380558423598848407141 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanH0) = N3.frac (40879320984398537395769632801808854065116367854091440357611396651581530685593825813100149686519774855427329167476380558423598848407141) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41138382393 : Int) * (23494517421550254622535652120575625910642082692545647400527610327235826941238002363335704740266474505914196068391698970990848801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (966526441826734753528387532211861441987312845963869893370651263596323311398220482046341944635224972942283937908674892775566152079183560793 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanP6) = N3.frac (966526441826734753528387532211861441987312845963869893370651263596323311398220482046341944635224972942283937908674892775566152079183560793) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (966526441826734753528387532211861441987312845963869893370651263596323311398220482046341944635224972942283937908674892775566152079183560793 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (966526441826734753528387532211861441987312845963869893370651263596323311398220482046341944635224972942283937908674892775566152079183560793 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanP6) / (13 : Rat)) = N3.frac (966526441826734753528387532211861441987312845963869893370651263596323311398220482046341944635224972942283937908674892775566152079183560793) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((40879320984398537395769632801808854065116367854091440357611396651581530685593825813100149686519774855427329167476380558423598848407141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (966526441826734753528387532211861441987312845963869893370651263596323311398220482046341944635224972942283937908674892775566152079183560793 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (642460866142595647343931974934067643073463769110428717604943570865219712431934778687208773507727647350888180897605759833942475173724569060641541625270166731303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanH0) - ((q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanP6) / (13 : Rat))) = N3.frac (642460866142595647343931974934067643073463769110428717604943570865219712431934778687208773507727647350888180897605759833942475173724569060641541625270166731303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((40879320984398537395769632801808854065116367854091440357611396651581530685593825813100149686519774855427329167476380558423598848407141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (966526441826734753528387532211861441987312845963869893370651263596323311398220482046341944635224972942283937908674892775566152079183560793 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (642460866142595648088157335140653403290322168913562027935174462257399530327336251656377723284357418526571478266728988999501107363404236497827478726241508541913 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanH0) + ((q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanP6) / (13 : Rat))) = N3.frac (642460866142595648088157335140653403290322168913562027935174462257399530327336251656377723284357418526571478266728988999501107363404236497827478726241508541913) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20569191197 : Int) * 1099511627776 - (41138382393 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G030082P05AtanUp - q11EdgeS003G030082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((642460866142595648088157335140653403290322168913562027935174462257399530327336251656377723284357418526571478266728988999501107363404236497827478726241508541913 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (642460866158219999582488876258718297425436966273833761639212642867449610910261237209170650213059550572404255582383922789763747510995953616102316594199490872793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanH0) + ((q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P05AtanUp - q11EdgeS003G030082P05AtanDown)) = N3.frac (642460866158219999582488876258718297425436966273833761639212642867449610910261237209170650213059550572404255582383922789763747510995953616102316594199490872793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G030082P05AtanSeries.lo = N3.frac (642460866142595647343931974934067643073463769110428717604943570865219712431934778687208773507727647350888180897605759833942475173724569060641541625270166731303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_657a0c1cf96a034a
  have hBridge52 : q11EdgeS003G030082P05AtanSeries.hi = N3.frac (642460866158219999582488876258718297425436966273833761639212642867449610910261237209170650213059550572404255582383922789763747510995953616102316594199490872793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50f73d72935d5840
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (642460866142595647343931974934067643073463769110428717604943570865219712431934778687208773507727647350888180897605759833942475173724569060641541625270166731303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (642460866142595647343931974934067643073463769110428717604943570865219712431934778687208773507727647350888180897605759833942475173724569060641541625270166731303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanH0) - ((q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanP6) / (13 : Rat))) = q11EdgeS003G030082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (642460866158219999582488876258718297425436966273833761639212642867449610910261237209170650213059550572404255582383922789763747510995953616102316594199490872793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (642460866158219999582488876258718297425436966273833761639212642867449610910261237209170650213059550572404255582383922789763747510995953616102316594199490872793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanH0) + ((q11EdgeS003G030082P05AtanDown * q11EdgeS003G030082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P05AtanUp - q11EdgeS003G030082P05AtanDown)) = q11EdgeS003G030082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b8ba24b38fca903c : q11EdgeS003G030082P05AtanShifted.lo = N3.frac (462626225668352938395764807969221747664761626712368303016957044606161795293588048264218654005786613081144987710812151754641487401814514519224221629279767015683987317658958711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02687d5692e12249 : q11EdgeS003G030082P05AtanShifted.hi = N3.frac (462626225669842992743081093447203730465765808637455985463122376988311219088558155164928332687945767187513003542405545366881576854156142236236299963980151722540899264107955337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanShifted_exact : atanS q11EdgeS003G030082P05AtanReduced = q11EdgeS003G030082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082P05AtanReduced q11EdgeS003G030082P05AtanRatio q11EdgeS003G030082P05AtanIndex q11EdgeS003G030082P05AtanSeries q11EdgeS003G030082P05AtanShifted
    q11EdgeS003G030082P05AtanIndex_exact q11EdgeS003G030082P05AtanRatio_exact q11EdgeS003G030082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G030082P05AtanSeries.lo = N3.frac (642460866142595647343931974934067643073463769110428717604943570865219712431934778687208773507727647350888180897605759833942475173724569060641541625270166731303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_657a0c1cf96a034a
  have hBridge9 : q11EdgeS003G030082P05AtanSeries.hi = N3.frac (642460866158219999582488876258718297425436966273833761639212642867449610910261237209170650213059550572404255582383922789763747510995953616102316594199490872793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50f73d72935d5840
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (642460866142595647343931974934067643073463769110428717604943570865219712431934778687208773507727647350888180897605759833942475173724569060641541625270166731303 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (462626225668352938395764807969221747664761626712368303016957044606161795293588048264218654005786613081144987710812151754641487401814514519224221629279767015683987317658958711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G030082P05AtanSeries.lo) = N3.frac (462626225668352938395764807969221747664761626712368303016957044606161795293588048264218654005786613081144987710812151754641487401814514519224221629279767015683987317658958711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (642460866158219999582488876258718297425436966273833761639212642867449610910261237209170650213059550572404255582383922789763747510995953616102316594199490872793 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (462626225669842992743081093447203730465765808637455985463122376988311219088558155164928332687945767187513003542405545366881576854156142236236299963980151722540899264107955337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G030082P05AtanSeries.hi) = N3.frac (462626225669842992743081093447203730465765808637455985463122376988311219088558155164928332687945767187513003542405545366881576854156142236236299963980151722540899264107955337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G030082P05AtanShifted.lo = N3.frac (462626225668352938395764807969221747664761626712368303016957044606161795293588048264218654005786613081144987710812151754641487401814514519224221629279767015683987317658958711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8ba24b38fca903c
  have hBridge21 : q11EdgeS003G030082P05AtanShifted.hi = N3.frac (462626225669842992743081093447203730465765808637455985463122376988311219088558155164928332687945767187513003542405545366881576854156142236236299963980151722540899264107955337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02687d5692e12249
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (462626225668352938395764807969221747664761626712368303016957044606161795293588048264218654005786613081144987710812151754641487401814514519224221629279767015683987317658958711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (462626225668352938395764807969221747664761626712368303016957044606161795293588048264218654005786613081144987710812151754641487401814514519224221629279767015683987317658958711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G030082P05AtanSeries.lo) = q11EdgeS003G030082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (462626225669842992743081093447203730465765808637455985463122376988311219088558155164928332687945767187513003542405545366881576854156142236236299963980151722540899264107955337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (462626225669842992743081093447203730465765808637455985463122376988311219088558155164928332687945767187513003542405545366881576854156142236236299963980151722540899264107955337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G030082P05AtanSeries.hi) = q11EdgeS003G030082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G030082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f4de9e1694d67f62 : q11EdgeS003G030082P05AtanPositive.lo = N3.frac (2110859660825767777253915420760062764748615615132758076524408992641979575820853139569361217056486160755451088235133687345366113752480757253441896922532619848957425150574934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99e78c6100540b70 : q11EdgeS003G030082P05AtanPositive.hi = N3.frac (2110859660827257831609423366234304842579327804274156825848996471744351769251505183118731470564148012935414487472772656110876297131851604048154541441739082751930291737316344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P05AtanPositive_exact : atanP q11EdgeS003G030082P05AtanMagnitude = q11EdgeS003G030082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082P05AtanMagnitude q11EdgeS003G030082P05AtanReduced q11EdgeS003G030082P05AtanShifted q11EdgeS003G030082P05AtanPositive
    q11EdgeS003G030082P05AtanReduced_exact q11EdgeS003G030082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P05AtanMagnitude = N3.frac (17543365388636081) (5089838085937500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5089838085937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5089838085937499 rfl
  have hInt7 : (1 : Int) * 5089838085937500 < (17543365388636081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12453527302698580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082P05AtanShifted.lo = N3.frac (462626225668352938395764807969221747664761626712368303016957044606161795293588048264218654005786613081144987710812151754641487401814514519224221629279767015683987317658958711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8ba24b38fca903c
  have hBridge24 : q11EdgeS003G030082P05AtanShifted.hi = N3.frac (462626225669842992743081093447203730465765808637455985463122376988311219088558155164928332687945767187513003542405545366881576854156142236236299963980151722540899264107955337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02687d5692e12249
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (462626225669842992743081093447203730465765808637455985463122376988311219088558155164928332687945767187513003542405545366881576854156142236236299963980151722540899264107955337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2110859660825767777253915420760062764748615615132758076524408992641979575820853139569361217056486160755451088235133687345366113752480757253441896922532619848957425150574934903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P05AtanShifted.hi) = N3.frac (2110859660825767777253915420760062764748615615132758076524408992641979575820853139569361217056486160755451088235133687345366113752480757253441896922532619848957425150574934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (462626225668352938395764807969221747664761626712368303016957044606161795293588048264218654005786613081144987710812151754641487401814514519224221629279767015683987317658958711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2110859660827257831609423366234304842579327804274156825848996471744351769251505183118731470564148012935414487472772656110876297131851604048154541441739082751930291737316344969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P05AtanShifted.lo) = N3.frac (2110859660827257831609423366234304842579327804274156825848996471744351769251505183118731470564148012935414487472772656110876297131851604048154541441739082751930291737316344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082P05AtanPositive.lo = N3.frac (2110859660825767777253915420760062764748615615132758076524408992641979575820853139569361217056486160755451088235133687345366113752480757253441896922532619848957425150574934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4de9e1694d67f62
  have hBridge46 : q11EdgeS003G030082P05AtanPositive.hi = N3.frac (2110859660827257831609423366234304842579327804274156825848996471744351769251505183118731470564148012935414487472772656110876297131851604048154541441739082751930291737316344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99e78c6100540b70
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2110859660825767777253915420760062764748615615132758076524408992641979575820853139569361217056486160755451088235133687345366113752480757253441896922532619848957425150574934903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2110859660825767777253915420760062764748615615132758076524408992641979575820853139569361217056486160755451088235133687345366113752480757253441896922532619848957425150574934903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P05AtanShifted.hi) = q11EdgeS003G030082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2110859660827257831609423366234304842579327804274156825848996471744351769251505183118731470564148012935414487472772656110876297131851604048154541441739082751930291737316344969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2110859660827257831609423366234304842579327804274156825848996471744351769251505183118731470564148012935414487472772656110876297131851604048154541441739082751930291737316344969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P05AtanShifted.lo) = q11EdgeS003G030082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082P05AtanValue_exact : atanI q11EdgeS003G030082P05AtanArgument = q11EdgeS003G030082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082P05AtanArgument q11EdgeS003G030082P05AtanMagnitude q11EdgeS003G030082P05AtanPositive q11EdgeS003G030082P05AtanValue
    q11EdgeS003G030082P05AtanMagnitude_exact q11EdgeS003G030082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P05AtanArgument = N3.frac (17543365388636081) (5089838085937500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5089838085937500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5089838085937499 rfl
  have hInt7 : (0 : Int) * 5089838085937500 ≤ (17543365388636081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17543365388636081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P05AtanPositive.lo = N3.frac (2110859660825767777253915420760062764748615615132758076524408992641979575820853139569361217056486160755451088235133687345366113752480757253441896922532619848957425150574934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4de9e1694d67f62
  have hBridge10 : q11EdgeS003G030082P05AtanPositive.hi = N3.frac (2110859660827257831609423366234304842579327804274156825848996471744351769251505183118731470564148012935414487472772656110876297131851604048154541441739082751930291737316344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99e78c6100540b70
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1416632735453 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2110859660825767777253915420760062764748615615132758076524408992641979575820853139569361217056486160755451088235133687345366113752480757253441896922532619848957425150574934903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 665154773225219009282443253479008684011486553369674165619069488277183287072166378568084558302256293433324425803182581917964832076094653148985160500648119830328577462766665728 rfl
  have hInt13 : (2110859660825767777253915420760062764748615615132758076524408992641979575820853139569361217056486160755451088235133687345366113752480757253441896922532619848957425150574934903 : Int) * 1099511627776 < ((1416632735453 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 973177226026799996659158189783204691672942790674879761517317841454931678028373236150992122906858737220694359602661233622148404825120986074205767557834568169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G030082P05AtanPositive.lo) = N3.frac (1416632735453) 1099511627776 := root129_rdn_cert (1416632735453 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1416632735455 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2110859660827257831609423366234304842579327804274156825848996471744351769251505183118731470564148012935414487472772656110876297131851604048154541441739082751930291737316344969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 665154863872459723026201085735637356550787908692879966040315900480830498000554817772064655263792450657885634773461740934151893188890899408137154709220322179257458715938258943 rfl
  have hInt17 : (2110859660827257831609423366234304842579327804274156825848996471744351769251505183118731470564148012935414487472772656110876297131851604048154541441739082751930291737316344969 : Int) * 1099511627776 ≤ (1416632735455 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 973177135379559282915400357526576019133641435351673961096071429251284467099984796947012025945322579996133150632382074605961343712324739815053773349262365820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G030082P05AtanPositive.hi) = N3.frac (1416632735455) 1099511627776 := root129_rup_cert (1416632735455 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082P05AtanValue.lo = N3.frac (1416632735453) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G030082P05AtanValue.hi = N3.frac (1416632735455) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1416632735453 : Int) * 1099511627776 = (1416632735453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082P05AtanPositive.lo) = q11EdgeS003G030082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1416632735455 : Int) * 1099511627776 = (1416632735455 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082P05AtanPositive.hi) = q11EdgeS003G030082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082P05 : EV := ⟨⟨((-173821554761 : Rat) / 549755813888), ((-347643109519 : Rat) / 1099511627776)⟩, ⟨((895143511289 : Rat) / 2199023255552), ((895143511291 : Rat) / 2199023255552)⟩, ⟨((1416632735453 : Rat) / 1099511627776), ((1416632735455 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G030082P05AtU_exact : edge q11EdgeS003G030082P05U q11EdgeS003G030082Y = q11EdgeS003G030082P05 := by
  refine q11Edge082_exact q11EdgeS003G030082P05U q11EdgeS003G030082Y q11EdgeS003G030082P05LogArgument q11EdgeS003G030082P05AtanArgument q11EdgeS003G030082P05LogValue q11EdgeS003G030082P05AtanValue q11EdgeS003G030082P05
    q11EdgeS003G030082P05LogArgument_exact q11EdgeS003G030082P05AtanArgument_exact q11EdgeS003G030082P05LogValue_exact q11EdgeS003G030082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P05U = N3.frac (228063750052269053) (158059355364422500) := rfl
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
  have hInt18 : (0 : Int) * 158059355364422500 ≤ (228063750052269053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228063750052269053 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082P05LogValue.lo = N3.frac (895143511289) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G030082P05LogValue.hi = N3.frac (895143511291) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (895143511289 : Int) * (2199023255552 : Int) = (895143511289 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.lo) = N3.frac (895143511289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (895143511291 : Int) * (2199023255552 : Int) = (895143511291 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.hi) = N3.frac (895143511291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082P05AtanValue.lo = N3.frac (1416632735453) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G030082P05AtanValue.hi = N3.frac (1416632735455) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((895143511289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1303879744263 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1303879744263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (228063750052269053 : Int) * (-1303879744263 : Int) * (347576198203922841306398720000 : Int) = (-297367704093813325708509192939 : Int) * 158059355364422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.lo) - (1 : Rat))) = N3.frac (-297367704093813325708509192939) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (1416632735453 : Int) * (69515239640784568261279744 : Int) = (37494242503611412048359375 : Int) * 63223742145769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082P05AtanValue.lo) = N3.frac (37494242503611412048359375) (69515239640784568261279744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-297367704093813325708509192939 : Int) * 69515239640784568261279744 + (37494242503611412048359375 : Int) * 347576198203922841306398720000) * (347576198203922841306398720000 : Int) = (-109896491575756265466712317939 : Int) * 347576198203922841306398720000 * 69515239640784568261279744 := rfl
  have hBridge57 : ((q11EdgeS003G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P05AtanValue.lo)) = N3.frac (-109896491575756265466712317939) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((895143511291 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1303879744261 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1303879744261) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (158059355364422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (228063750052269053 : Int) * (-1303879744261 : Int) * (347576198203922841306398720000 : Int) = (-297367704093357198208404654833 : Int) * 158059355364422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.hi) - (1 : Rat))) = N3.frac (-297367704093357198208404654833) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (1416632735455 : Int) * (69515239640784568261279744 : Int) = (37494242503664346364453125 : Int) * 63223742145769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082P05AtanValue.hi) = N3.frac (37494242503664346364453125) (69515239640784568261279744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-297367704093357198208404654833 : Int) * 69515239640784568261279744 + (37494242503664346364453125 : Int) * 347576198203922841306398720000) * (347576198203922841306398720000 : Int) = (-109896491575035466386139029833 : Int) * 347576198203922841306398720000 * 69515239640784568261279744 := rfl
  have hBridge77 : ((q11EdgeS003G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P05AtanValue.hi)) = N3.frac (-109896491575035466386139029833) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347576198203922841306398720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-347643109522 : Int) * 347576198203922841306398720000 ≤ (-109896491575756265466712317939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115485348782158736140676366336 rfl
  have hInt80 : (-109896491575756265466712317939 : Int) * 1099511627776 < ((-347643109522 : Int)+1) * 347576198203922841306398720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232090849421764105165722353663 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P05AtanValue.lo))) = N3.frac (-347643109522) 1099511627776 := root129_rdn_cert (-347643109522 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (347576198203922841306398720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-347643109519 : Int)-1) * 347576198203922841306398720000 < (-109896491575035466386139029833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212859922754893238220558958591 rfl
  have hInt84 : (-109896491575035466386139029833 : Int) * 1099511627776 ≤ (-347643109519 : Int) * 347576198203922841306398720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134716275449029603085839761408 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P05AtanValue.hi))) = N3.frac (-347643109519) 1099511627776 := root129_rup_cert (-347643109519 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082P05.g.lo = N3.frac (-173821554761) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-347643109522 : Int) * 549755813888 = (-173821554761 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P05AtanValue.lo))) = q11EdgeS003G030082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082P05.g.hi = N3.frac (-347643109519) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-347643109519 : Int) * 1099511627776 = (-347643109519 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P05AtanValue.hi))) = q11EdgeS003G030082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082P05.l.lo = N3.frac (895143511289) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (895143511289 : Int) * 2199023255552 = (895143511289 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.lo) = q11EdgeS003G030082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082P05.l.hi = N3.frac (895143511291) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (895143511291 : Int) * 2199023255552 = (895143511291 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P05LogValue.hi) = q11EdgeS003G030082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082P05.a.lo = N3.frac (1416632735453) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1416632735453 : Int) * 1099511627776 = (1416632735453 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G030082P05AtanValue.lo = q11EdgeS003G030082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082P05.a.hi = N3.frac (1416632735455) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1416632735455 : Int) * 1099511627776 = (1416632735455 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G030082P05AtanValue.hi = q11EdgeS003G030082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082P05_exact : edge (q11EdgeS003G030082X - pinnedEdge 5) q11EdgeS003G030082Y = q11EdgeS003G030082P05 := by
  rw [q11EdgeS003G030082P05U_exact]
  exact q11EdgeS003G030082P05AtU_exact

end Li2Lean.P0.Q11Data
end
