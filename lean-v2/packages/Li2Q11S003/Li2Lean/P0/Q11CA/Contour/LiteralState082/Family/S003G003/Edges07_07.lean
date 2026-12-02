/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G003.Coordinates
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
def q11EdgeS003G003082P07U : Rat := ((49605057414628008043 : Rat) / 39415095738215175625)
def q11EdgeS003G003082P07LogArgument : Rat := ((2532890131685658402418710861956072689849 : Rat) / 1553549772052668100363764273049594140625)
def q11EdgeS003G003082P07AtanArgument : Rat := ((49605057414628008043 : Rat) / 8498729939062500000)
theorem q11EdgeS003G003082P07U_exact : q11EdgeS003G003082X - pinnedEdge 7 = q11EdgeS003G003082P07U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39415095738215175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 32 - (36 : Int) * 315320765905721405000) * (39415095738215175625 : Int) = (49605057414628008043 : Int) * 315320765905721405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G003082X - pinnedEdge 7) = N3.frac (49605057414628008043) (39415095738215175625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082P07U = N3.frac (49605057414628008043) (39415095738215175625) := rfl
  have hInt9 : (39415095738215175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39415095738215175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49605057414628008043 : Int) * 39415095738215175625 = (49605057414628008043 : Int) * 39415095738215175625 := rfl
  have hBridge12 : (q11EdgeS003G003082X - pinnedEdge 7) = q11EdgeS003G003082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082P07LogArgument_exact : q11EdgeS003G003082P07U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082P07LogArgument := by
  have hBridge1 : q11EdgeS003G003082P07U = N3.frac (49605057414628008043) (39415095738215175625) := rfl
  have hInt2 : (39415095738215175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39415095738215175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1553549772052668100363764273049594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49605057414628008043 : Int) * (49605057414628008043 : Int) * (1553549772052668100363764273049594140625 : Int) = (2460661721108541117455331955706072689849 : Int) * 39415095738215175625 * 39415095738215175625 := rfl
  have hBridge6 : (q11EdgeS003G003082P07U * q11EdgeS003G003082P07U) = N3.frac (2460661721108541117455331955706072689849) (1553549772052668100363764273049594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07U ^ 2) = (q11EdgeS003G003082P07U * q11EdgeS003G003082P07U) := pow_two q11EdgeS003G003082P07U
  have hBridge8 : (q11EdgeS003G003082P07U ^ 2) = N3.frac (2460661721108541117455331955706072689849) (1553549772052668100363764273049594140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt10 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13597967902500000 : Int) * (13597967902500000 : Int) * (3977087416454830336931236539006961 : Int) = (184904731077420249506250000000000 : Int) * 63064153181144281 * 63064153181144281 := rfl
  have hBridge14 : (q11EdgeS003G003082Y * q11EdgeS003G003082Y) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G003082Y ^ 2) = (q11EdgeS003G003082Y * q11EdgeS003G003082Y) := pow_two q11EdgeS003G003082Y
  have hBridge16 : (q11EdgeS003G003082Y ^ 2) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := hBridge15.trans hBridge14
  have hInt17 : (1553549772052668100363764273049594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1553549772052668100363764273049594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2460661721108541117455331955706072689849 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 1553549772052668100363764273049594140625) * (1553549772052668100363764273049594140625 : Int) = (2532890131685658402418710861956072689849 : Int) * 1553549772052668100363764273049594140625 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082P07U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (2532890131685658402418710861956072689849) (1553549772052668100363764273049594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082P07LogArgument = N3.frac (2532890131685658402418710861956072689849) (1553549772052668100363764273049594140625) := rfl
  have hInt23 : (1553549772052668100363764273049594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1553549772052668100363764273049594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2532890131685658402418710861956072689849 : Int) * 1553549772052668100363764273049594140625 = (2532890131685658402418710861956072689849 : Int) * 1553549772052668100363764273049594140625 := rfl
  have hBridge26 : ((q11EdgeS003G003082P07U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082P07AtanArgument_exact : q11EdgeS003G003082P07U / q11EdgeS003G003082Y = q11EdgeS003G003082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G003082P07U = N3.frac (49605057414628008043) (39415095738215175625) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (39415095738215175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8498729939062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49605057414628008043 : Int) * 63064153181144281 * (8498729939062500000 : Int) = (49605057414628008043 : Int) * 39415095738215175625 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082P07U / q11EdgeS003G003082Y) = N3.frac (49605057414628008043) (8498729939062500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082P07AtanArgument = N3.frac (49605057414628008043) (8498729939062500000) := rfl
  have hInt10 : (8498729939062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8498729939062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49605057414628008043 : Int) * 8498729939062500000 = (49605057414628008043 : Int) * 8498729939062500000 := rfl
  have hBridge13 : (q11EdgeS003G003082P07U / q11EdgeS003G003082Y) = q11EdgeS003G003082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082P07LogK : Int := 1
def q11EdgeS003G003082P07LogDown : Rat := ((896315715713 : Rat) / 1099511627776)
def q11EdgeS003G003082P07LogUp : Rat := ((448157857857 : Rat) / 549755813888)
def q11EdgeS003G003082P07LogY : Rat := ((-203195912063 : Rat) / 1995827343489)
theorem q11EdgeS003G003082P07LogK_exact : logRed q11EdgeS003G003082P07LogArgument = q11EdgeS003G003082P07LogK := by
  have hBridge1 : q11EdgeS003G003082P07LogArgument = N3.frac (2532890131685658402418710861956072689849) (1553549772052668100363764273049594140625) := rfl
  have hInt2 : (1553549772052668100363764273049594140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7510275821493701411864050243664681101 : Int) * 2532890131685658402418710861956072689849 + (12244669502519095489900186170699484934 : Int) * 1553549772052668100363764273049594140625 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082P07LogArgument.num = (2532890131685658402418710861956072689849 : Int) ∧ q11EdgeS003G003082P07LogArgument.den = (1553549772052668100363764273049594140625 : Nat) := N3.canonical hInt2 (-7510275821493701411864050243664681101) (12244669502519095489900186170699484934) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2532890131685658402418710861956072689849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2532890131685658402418710861956072689849 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2532890131685658402418710861956072689849 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1553549772052668100363764273049594140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1553549772052668100363764273049594140625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1553549772052668100363764273049594140625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1553549772052668100363764273049594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1553549772052668100363764273049594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2532890131685658402418710861956072689849 : Int) * 1 * (1553549772052668100363764273049594140625 : Int) = (2532890131685658402418710861956072689849 : Int) * 1553549772052668100363764273049594140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082P07LogArgument / pow2z (0 : Int)) = N3.frac (2532890131685658402418710861956072689849) (1553549772052668100363764273049594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1553549772052668100363764273049594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1553549772052668100363764273049594140624 rfl
  have hInt41 : (4 : Int) * 1553549772052668100363764273049594140625 < (2532890131685658402418710861956072689849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1384471306846302805801075493669841507046 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G003082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G003082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2532890131685658402418710861956072689849 : Int) - (Nat.log2 1553549772052668100363764273049594140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G003082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G003082P07LogDown_exact : rdn (q11EdgeS003G003082P07LogArgument / pow2z q11EdgeS003G003082P07LogK) = q11EdgeS003G003082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G003082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P07LogArgument = N3.frac (2532890131685658402418710861956072689849) (1553549772052668100363764273049594140625) := rfl
  have hInt10 : (1553549772052668100363764273049594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3107099544105336200727528546099188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2532890131685658402418710861956072689849 : Int) * 1 * (3107099544105336200727528546099188281250 : Int) = (2532890131685658402418710861956072689849 : Int) * 1553549772052668100363764273049594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P07LogArgument / pow2z q11EdgeS003G003082P07LogK) = N3.frac (2532890131685658402418710861956072689849) (3107099544105336200727528546099188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3107099544105336200727528546099188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (896315715713 : Int) * 3107099544105336200727528546099188281250 ≤ (2532890131685658402418710861956072689849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1154837780105455250281256027116693364574 rfl
  have hInt18 : (2532890131685658402418710861956072689849 : Int) * 1099511627776 < ((896315715713 : Int)+1) * 3107099544105336200727528546099188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1952261763999880950446272518982494916675 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082P07LogArgument / pow2z q11EdgeS003G003082P07LogK)) = N3.frac (896315715713) 1099511627776 := root129_rdn_cert (896315715713 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P07LogDown = N3.frac (896315715713) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896315715713 : Int) * 1099511627776 = (896315715713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082P07LogArgument / pow2z q11EdgeS003G003082P07LogK)) = q11EdgeS003G003082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P07LogUp_exact : rup (q11EdgeS003G003082P07LogArgument / pow2z q11EdgeS003G003082P07LogK) = q11EdgeS003G003082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G003082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P07LogArgument = N3.frac (2532890131685658402418710861956072689849) (1553549772052668100363764273049594140625) := rfl
  have hInt10 : (1553549772052668100363764273049594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3107099544105336200727528546099188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2532890131685658402418710861956072689849 : Int) * 1 * (3107099544105336200727528546099188281250 : Int) = (2532890131685658402418710861956072689849 : Int) * 1553549772052668100363764273049594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P07LogArgument / pow2z q11EdgeS003G003082P07LogK) = N3.frac (2532890131685658402418710861956072689849) (3107099544105336200727528546099188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3107099544105336200727528546099188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((896315715714 : Int)-1) * 3107099544105336200727528546099188281250 < (2532890131685658402418710861956072689849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154837780105455250281256027116693364573 rfl
  have hInt18 : (2532890131685658402418710861956072689849 : Int) * 1099511627776 ≤ (896315715714 : Int) * 3107099544105336200727528546099188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1952261763999880950446272518982494916676 rfl
  have hBridge19 : (rup (q11EdgeS003G003082P07LogArgument / pow2z q11EdgeS003G003082P07LogK)) = N3.frac (896315715714) 1099511627776 := root129_rup_cert (896315715714 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P07LogUp = N3.frac (448157857857) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896315715714 : Int) * 549755813888 = (448157857857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082P07LogArgument / pow2z q11EdgeS003G003082P07LogK)) = q11EdgeS003G003082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P07LogY_exact : logCoordinate q11EdgeS003G003082P07LogDown = q11EdgeS003G003082P07LogY := by
  have hBridge1 : q11EdgeS003G003082P07LogDown = N3.frac (896315715713) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((896315715713 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-203195912063 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082P07LogDown - (1 : Rat)) = N3.frac (-203195912063) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((896315715713 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1995827343489 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082P07LogDown + (1 : Rat)) = N3.frac (1995827343489) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-203195912063 : Int) * 1099511627776 * (1995827343489 : Int) = (-203195912063 : Int) * 1099511627776 * (1995827343489 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082P07LogDown - (1 : Rat)) / (q11EdgeS003G003082P07LogDown + (1 : Rat))) = N3.frac (-203195912063) (1995827343489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082P07LogDown = ((q11EdgeS003G003082P07LogDown - (1 : Rat)) / (q11EdgeS003G003082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082P07LogDown = N3.frac (-203195912063) (1995827343489) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt23 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-203195912063 : Int) * 1995827343489 = (-203195912063 : Int) * 1995827343489 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082P07LogDown = q11EdgeS003G003082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082P07LogH0 : Rat := ((55347714721521395349242741889102878975210601140484393203761290470264571469885225157359098275308323720166531744021348133187476 : Rat) / 55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055)
def q11EdgeS003G003082P07LogH1 : Rat := ((4644487738784206050282626562275983812400738246048409752791896388533819708858527161537602045026025309 : Rat) / 13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455)
def q11EdgeS003G003082P07LogH2 : Rat := ((700422419473755737122533007445116778932585747742549446630009434913028571296 : Rat) / 3476165934943152394592131046427705018965014777536890611769407349904857580855)
def q11EdgeS003G003082P07LogH3 : Rat := ((25136406488849175264570615114423239787124266022225 : Rat) / 174535815038691637854582294577164522088723563927051)
def q11EdgeS003G003082P07LogH4 : Rat := ((4909799093701552950874228 : Rat) / 43816594635201946697624331)
def q11EdgeS003G003082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P07LogP1 : Rat := ((41288578679114428915969 : Rat) / 3983326785018358790693121)
def q11EdgeS003G003082P07LogP2 : Rat := ((1704746729341422599641290566026711840463208961 : Rat) / 15866892276244694350416572234287683826247596720641)
def q11EdgeS003G003082P07LogP3 : Rat := ((70386569462376317179318379945859607008348682046468084391234356798209 : Rat) / 63203016998966407174402382662321909435727541409761647486716497270997410561)
def q11EdgeS003G003082P07LogP4 : Rat := ((2906161411200277561006902723091008058255746352281381931269238753972855779520159021550699521 : Rat) / 251758270505953537973270970058356413973603914380720995519524782546681447983847416241004177395450881)
def q11EdgeS003G003082P07LogP5 : Rat := ((119991274080548880804186312560900371433444937007074737672115519150300582337930920806789382028114655014561677550849 : Rat) / 1002835462256262207167925808061149446403573956320685144881880012334310338134702387169805725131014521513454471120106300089601)
def q11EdgeS003G003082P07LogP6 : Rat := ((4954269160681926320007815734364560197713566531428542644781397970329702045774489145415480420147927419482448284910615662420304773945607681 : Rat) / 3994621357771636630146419826623600669687492913794896622113850529697344362651683526138740996877529988714502864786678286169937736081046164767194334721)
theorem q11EdgeS003G003082P07LogH6_exact : hsum (q11EdgeS003G003082P07LogY ^ 2) 6 0 = q11EdgeS003G003082P07LogH6 := by
  have hBridge1 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt2 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge6 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge8 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082P07LogH5_exact : hsum (q11EdgeS003G003082P07LogY ^ 2) 5 1 = q11EdgeS003G003082P07LogH5 := by
  have hBridge1 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt2 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge6 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge8 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41288578679114428915969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3983326785018358790693121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH6)) = q11EdgeS003G003082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P07LogY ^ 2) 5 0 q11EdgeS003G003082P07LogH6 q11EdgeS003G003082P07LogH5 q11EdgeS003G003082P07LogH6_exact hBridge32
theorem q11EdgeS003G003082P07LogH4_exact : hsum (q11EdgeS003G003082P07LogY ^ 2) 4 2 = q11EdgeS003G003082P07LogH4 := by
  have hBridge1 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt2 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge6 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge8 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P07LogH4 = N3.frac (4909799093701552950874228) (43816594635201946697624331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43816594635201946697624331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41288578679114428915969 : Int) * (1 : Int) * (43816594635201946697624331 : Int) = (41288578679114428915969 : Int) * 3983326785018358790693121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH5) = N3.frac (41288578679114428915969) (43816594635201946697624331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43816594635201946697624331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43816594635201946697624331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43816594635201946697624331 + (41288578679114428915969 : Int) * 9) * (43816594635201946697624331 : Int) = (4909799093701552950874228 : Int) * 9 * 43816594635201946697624331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH5)) = N3.frac (4909799093701552950874228) (43816594635201946697624331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43816594635201946697624331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43816594635201946697624331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4909799093701552950874228 : Int) * 43816594635201946697624331 = (4909799093701552950874228 : Int) * 43816594635201946697624331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH5)) = q11EdgeS003G003082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P07LogY ^ 2) 4 1 q11EdgeS003G003082P07LogH5 q11EdgeS003G003082P07LogH4 q11EdgeS003G003082P07LogH5_exact hBridge32
theorem q11EdgeS003G003082P07LogH3_exact : hsum (q11EdgeS003G003082P07LogY ^ 2) 3 3 = q11EdgeS003G003082P07LogH3 := by
  have hBridge1 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt2 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge6 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge8 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P07LogH3 = N3.frac (25136406488849175264570615114423239787124266022225) (174535815038691637854582294577164522088723563927051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P07LogH4 = N3.frac (4909799093701552950874228) (43816594635201946697624331) := rfl
  have hInt19 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43816594635201946697624331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174535815038691637854582294577164522088723563927051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41288578679114428915969 : Int) * (4909799093701552950874228 : Int) * (174535815038691637854582294577164522088723563927051 : Int) = (202718626178941285344573031971165203020899746932 : Int) * 3983326785018358790693121 * 43816594635201946697624331 := rfl
  have hBridge23 : ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH4) = N3.frac (202718626178941285344573031971165203020899746932) (174535815038691637854582294577164522088723563927051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174535815038691637854582294577164522088723563927051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174535815038691637854582294577164522088723563927051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174535815038691637854582294577164522088723563927051 + (202718626178941285344573031971165203020899746932 : Int) * 7) * (174535815038691637854582294577164522088723563927051 : Int) = (25136406488849175264570615114423239787124266022225 : Int) * 7 * 174535815038691637854582294577164522088723563927051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH4)) = N3.frac (25136406488849175264570615114423239787124266022225) (174535815038691637854582294577164522088723563927051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174535815038691637854582294577164522088723563927051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174535815038691637854582294577164522088723563927051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25136406488849175264570615114423239787124266022225 : Int) * 174535815038691637854582294577164522088723563927051 = (25136406488849175264570615114423239787124266022225 : Int) * 174535815038691637854582294577164522088723563927051 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH4)) = q11EdgeS003G003082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P07LogY ^ 2) 3 2 q11EdgeS003G003082P07LogH4 q11EdgeS003G003082P07LogH3 q11EdgeS003G003082P07LogH4_exact hBridge32
theorem q11EdgeS003G003082P07LogH2_exact : hsum (q11EdgeS003G003082P07LogY ^ 2) 2 4 = q11EdgeS003G003082P07LogH2 := by
  have hBridge1 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt2 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge6 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge8 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P07LogH2 = N3.frac (700422419473755737122533007445116778932585747742549446630009434913028571296) (3476165934943152394592131046427705018965014777536890611769407349904857580855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P07LogH3 = N3.frac (25136406488849175264570615114423239787124266022225) (174535815038691637854582294577164522088723563927051) := rfl
  have hInt19 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174535815038691637854582294577164522088723563927051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (695233186988630478918426209285541003793002955507378122353881469980971516171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41288578679114428915969 : Int) * (25136406488849175264570615114423239787124266022225 : Int) * (695233186988630478918426209285541003793002955507378122353881469980971516171 : Int) = (1037846497025051640821359631915155027916558447034264855225592986411411025 : Int) * 3983326785018358790693121 * 174535815038691637854582294577164522088723563927051 := rfl
  have hBridge23 : ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH3) = N3.frac (1037846497025051640821359631915155027916558447034264855225592986411411025) (695233186988630478918426209285541003793002955507378122353881469980971516171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (695233186988630478918426209285541003793002955507378122353881469980971516171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3476165934943152394592131046427705018965014777536890611769407349904857580855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 695233186988630478918426209285541003793002955507378122353881469980971516171 + (1037846497025051640821359631915155027916558447034264855225592986411411025 : Int) * 5) * (3476165934943152394592131046427705018965014777536890611769407349904857580855 : Int) = (700422419473755737122533007445116778932585747742549446630009434913028571296 : Int) * 5 * 695233186988630478918426209285541003793002955507378122353881469980971516171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH3)) = N3.frac (700422419473755737122533007445116778932585747742549446630009434913028571296) (3476165934943152394592131046427705018965014777536890611769407349904857580855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3476165934943152394592131046427705018965014777536890611769407349904857580855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3476165934943152394592131046427705018965014777536890611769407349904857580855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (700422419473755737122533007445116778932585747742549446630009434913028571296 : Int) * 3476165934943152394592131046427705018965014777536890611769407349904857580855 = (700422419473755737122533007445116778932585747742549446630009434913028571296 : Int) * 3476165934943152394592131046427705018965014777536890611769407349904857580855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH3)) = q11EdgeS003G003082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P07LogY ^ 2) 2 3 q11EdgeS003G003082P07LogH3 q11EdgeS003G003082P07LogH2 q11EdgeS003G003082P07LogH3_exact hBridge32
theorem q11EdgeS003G003082P07LogH1_exact : hsum (q11EdgeS003G003082P07LogY ^ 2) 1 5 = q11EdgeS003G003082P07LogH1 := by
  have hBridge1 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt2 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge6 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge8 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P07LogH1 = N3.frac (4644487738784206050282626562275983812400738246048409752791896388533819708858527161537602045026025309) (13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P07LogH2 = N3.frac (700422419473755737122533007445116778932585747742549446630009434913028571296) (3476165934943152394592131046427705018965014777536890611769407349904857580855) := rfl
  have hInt19 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3476165934943152394592131046427705018965014777536890611769407349904857580855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41288578679114428915969 : Int) * (700422419473755737122533007445116778932585747742549446630009434913028571296 : Int) * (13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 : Int) = (28919446175057854105992111206116222884666482401858168267275375177993162487991197119192126109425824 : Int) * 3983326785018358790693121 * 3476165934943152394592131046427705018965014777536890611769407349904857580855 := rfl
  have hBridge23 : ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH2) = N3.frac (28919446175057854105992111206116222884666482401858168267275375177993162487991197119192126109425824) (13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 + (28919446175057854105992111206116222884666482401858168267275375177993162487991197119192126109425824 : Int) * 3) * (13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 : Int) = (4644487738784206050282626562275983812400738246048409752791896388533819708858527161537602045026025309 : Int) * 3 * 13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH2)) = N3.frac (4644487738784206050282626562275983812400738246048409752791896388533819708858527161537602045026025309) (13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4644487738784206050282626562275983812400738246048409752791896388533819708858527161537602045026025309 : Int) * 13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 = (4644487738784206050282626562275983812400738246048409752791896388533819708858527161537602045026025309 : Int) * 13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH2)) = q11EdgeS003G003082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P07LogY ^ 2) 1 4 q11EdgeS003G003082P07LogH2 q11EdgeS003G003082P07LogH1 q11EdgeS003G003082P07LogH2_exact hBridge32
theorem q11EdgeS003G003082P07LogH0_exact : hsum (q11EdgeS003G003082P07LogY ^ 2) 0 6 = q11EdgeS003G003082P07LogH0 := by
  have hBridge1 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt2 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge6 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge8 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P07LogH0 = N3.frac (55347714721521395349242741889102878975210601140484393203761290470264571469885225157359098275308323720166531744021348133187476) (55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P07LogH1 = N3.frac (4644487738784206050282626562275983812400738246048409752791896388533819708858527161537602045026025309) (13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455) := rfl
  have hInt19 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41288578679114428915969 : Int) * (4644487738784206050282626562275983812400738246048409752791896388533819708858527161537602045026025309 : Int) * (55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 : Int) = (191764297426973955006822445739659423014033542846710235257889791877502872476593863019783393102525036926535832415501628259421 : Int) * 3983326785018358790693121 * 13846704877827444588529903353209602768548215290939654753573863040067479639111607893255229756749798455 := rfl
  have hBridge23 : ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH1) = N3.frac (191764297426973955006822445739659423014033542846710235257889791877502872476593863019783393102525036926535832415501628259421) (55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 + (191764297426973955006822445739659423014033542846710235257889791877502872476593863019783393102525036926535832415501628259421 : Int) * 1) * (55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 : Int) = (55347714721521395349242741889102878975210601140484393203761290470264571469885225157359098275308323720166531744021348133187476 : Int) * 1 * 55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH1)) = N3.frac (55347714721521395349242741889102878975210601140484393203761290470264571469885225157359098275308323720166531744021348133187476) (55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55347714721521395349242741889102878975210601140484393203761290470264571469885225157359098275308323720166531744021348133187476 : Int) * 55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 = (55347714721521395349242741889102878975210601140484393203761290470264571469885225157359098275308323720166531744021348133187476 : Int) * 55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P07LogY ^ 2) * q11EdgeS003G003082P07LogH1)) = q11EdgeS003G003082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P07LogY ^ 2) 0 5 q11EdgeS003G003082P07LogH1 q11EdgeS003G003082P07LogH0 q11EdgeS003G003082P07LogH1_exact hBridge32
theorem q11EdgeS003G003082P07LogP0_exact : (q11EdgeS003G003082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P07LogP0 := by
  have hBridge1 : q11EdgeS003G003082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082P07LogP1_exact : (q11EdgeS003G003082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P07LogP1 := by
  have hBridge1 : q11EdgeS003G003082P07LogP1 = N3.frac (41288578679114428915969) (3983326785018358790693121) := rfl
  have hBridge2 : q11EdgeS003G003082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt4 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge8 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge10 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (41288578679114428915969 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1 * 3983326785018358790693121 := rfl
  have hBridge15 : (q11EdgeS003G003082P07LogP0 * (q11EdgeS003G003082P07LogY ^ 2)) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41288578679114428915969 : Int) * 3983326785018358790693121 = (41288578679114428915969 : Int) * 3983326785018358790693121 := rfl
  have hBridge19 : (q11EdgeS003G003082P07LogP0 * (q11EdgeS003G003082P07LogY ^ 2)) = q11EdgeS003G003082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P07LogY ^ 2) 0 q11EdgeS003G003082P07LogP0 q11EdgeS003G003082P07LogP1 q11EdgeS003G003082P07LogP0_exact hBridge19
theorem q11EdgeS003G003082P07LogP2_exact : (q11EdgeS003G003082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P07LogP2 := by
  have hBridge1 : q11EdgeS003G003082P07LogP2 = N3.frac (1704746729341422599641290566026711840463208961) (15866892276244694350416572234287683826247596720641) := rfl
  have hBridge2 : q11EdgeS003G003082P07LogP1 = N3.frac (41288578679114428915969) (3983326785018358790693121) := rfl
  have hBridge3 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt4 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge8 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge10 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge9.trans hBridge8
  have hInt11 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15866892276244694350416572234287683826247596720641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41288578679114428915969 : Int) * (41288578679114428915969 : Int) * (15866892276244694350416572234287683826247596720641 : Int) = (1704746729341422599641290566026711840463208961 : Int) * 3983326785018358790693121 * 3983326785018358790693121 := rfl
  have hBridge15 : (q11EdgeS003G003082P07LogP1 * (q11EdgeS003G003082P07LogY ^ 2)) = N3.frac (1704746729341422599641290566026711840463208961) (15866892276244694350416572234287683826247596720641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15866892276244694350416572234287683826247596720641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15866892276244694350416572234287683826247596720641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1704746729341422599641290566026711840463208961 : Int) * 15866892276244694350416572234287683826247596720641 = (1704746729341422599641290566026711840463208961 : Int) * 15866892276244694350416572234287683826247596720641 := rfl
  have hBridge19 : (q11EdgeS003G003082P07LogP1 * (q11EdgeS003G003082P07LogY ^ 2)) = q11EdgeS003G003082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P07LogY ^ 2) 1 q11EdgeS003G003082P07LogP1 q11EdgeS003G003082P07LogP2 q11EdgeS003G003082P07LogP1_exact hBridge19
theorem q11EdgeS003G003082P07LogP3_exact : (q11EdgeS003G003082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P07LogP3 := by
  have hBridge1 : q11EdgeS003G003082P07LogP3 = N3.frac (70386569462376317179318379945859607008348682046468084391234356798209) (63203016998966407174402382662321909435727541409761647486716497270997410561) := rfl
  have hBridge2 : q11EdgeS003G003082P07LogP2 = N3.frac (1704746729341422599641290566026711840463208961) (15866892276244694350416572234287683826247596720641) := rfl
  have hBridge3 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt4 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge8 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge10 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge9.trans hBridge8
  have hInt11 : (15866892276244694350416572234287683826247596720641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63203016998966407174402382662321909435727541409761647486716497270997410561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1704746729341422599641290566026711840463208961 : Int) * (41288578679114428915969 : Int) * (63203016998966407174402382662321909435727541409761647486716497270997410561 : Int) = (70386569462376317179318379945859607008348682046468084391234356798209 : Int) * 15866892276244694350416572234287683826247596720641 * 3983326785018358790693121 := rfl
  have hBridge15 : (q11EdgeS003G003082P07LogP2 * (q11EdgeS003G003082P07LogY ^ 2)) = N3.frac (70386569462376317179318379945859607008348682046468084391234356798209) (63203016998966407174402382662321909435727541409761647486716497270997410561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63203016998966407174402382662321909435727541409761647486716497270997410561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63203016998966407174402382662321909435727541409761647486716497270997410561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70386569462376317179318379945859607008348682046468084391234356798209 : Int) * 63203016998966407174402382662321909435727541409761647486716497270997410561 = (70386569462376317179318379945859607008348682046468084391234356798209 : Int) * 63203016998966407174402382662321909435727541409761647486716497270997410561 := rfl
  have hBridge19 : (q11EdgeS003G003082P07LogP2 * (q11EdgeS003G003082P07LogY ^ 2)) = q11EdgeS003G003082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P07LogY ^ 2) 2 q11EdgeS003G003082P07LogP2 q11EdgeS003G003082P07LogP3 q11EdgeS003G003082P07LogP2_exact hBridge19
theorem q11EdgeS003G003082P07LogP4_exact : (q11EdgeS003G003082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P07LogP4 := by
  have hBridge1 : q11EdgeS003G003082P07LogP4 = N3.frac (2906161411200277561006902723091008058255746352281381931269238753972855779520159021550699521) (251758270505953537973270970058356413973603914380720995519524782546681447983847416241004177395450881) := rfl
  have hBridge2 : q11EdgeS003G003082P07LogP3 = N3.frac (70386569462376317179318379945859607008348682046468084391234356798209) (63203016998966407174402382662321909435727541409761647486716497270997410561) := rfl
  have hBridge3 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt4 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge8 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge10 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge9.trans hBridge8
  have hInt11 : (63203016998966407174402382662321909435727541409761647486716497270997410561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (251758270505953537973270970058356413973603914380720995519524782546681447983847416241004177395450881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70386569462376317179318379945859607008348682046468084391234356798209 : Int) * (41288578679114428915969 : Int) * (251758270505953537973270970058356413973603914380720995519524782546681447983847416241004177395450881 : Int) = (2906161411200277561006902723091008058255746352281381931269238753972855779520159021550699521 : Int) * 63203016998966407174402382662321909435727541409761647486716497270997410561 * 3983326785018358790693121 := rfl
  have hBridge15 : (q11EdgeS003G003082P07LogP3 * (q11EdgeS003G003082P07LogY ^ 2)) = N3.frac (2906161411200277561006902723091008058255746352281381931269238753972855779520159021550699521) (251758270505953537973270970058356413973603914380720995519524782546681447983847416241004177395450881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (251758270505953537973270970058356413973603914380720995519524782546681447983847416241004177395450881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (251758270505953537973270970058356413973603914380720995519524782546681447983847416241004177395450881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2906161411200277561006902723091008058255746352281381931269238753972855779520159021550699521 : Int) * 251758270505953537973270970058356413973603914380720995519524782546681447983847416241004177395450881 = (2906161411200277561006902723091008058255746352281381931269238753972855779520159021550699521 : Int) * 251758270505953537973270970058356413973603914380720995519524782546681447983847416241004177395450881 := rfl
  have hBridge19 : (q11EdgeS003G003082P07LogP3 * (q11EdgeS003G003082P07LogY ^ 2)) = q11EdgeS003G003082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P07LogY ^ 2) 3 q11EdgeS003G003082P07LogP3 q11EdgeS003G003082P07LogP4 q11EdgeS003G003082P07LogP3_exact hBridge19
theorem q11EdgeS003G003082P07LogP5_exact : (q11EdgeS003G003082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P07LogP5 := by
  have hBridge1 : q11EdgeS003G003082P07LogP5 = N3.frac (119991274080548880804186312560900371433444937007074737672115519150300582337930920806789382028114655014561677550849) (1002835462256262207167925808061149446403573956320685144881880012334310338134702387169805725131014521513454471120106300089601) := rfl
  have hBridge2 : q11EdgeS003G003082P07LogP4 = N3.frac (2906161411200277561006902723091008058255746352281381931269238753972855779520159021550699521) (251758270505953537973270970058356413973603914380720995519524782546681447983847416241004177395450881) := rfl
  have hBridge3 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt4 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge8 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge10 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge9.trans hBridge8
  have hInt11 : (251758270505953537973270970058356413973603914380720995519524782546681447983847416241004177395450881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002835462256262207167925808061149446403573956320685144881880012334310338134702387169805725131014521513454471120106300089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2906161411200277561006902723091008058255746352281381931269238753972855779520159021550699521 : Int) * (41288578679114428915969 : Int) * (1002835462256262207167925808061149446403573956320685144881880012334310338134702387169805725131014521513454471120106300089601 : Int) = (119991274080548880804186312560900371433444937007074737672115519150300582337930920806789382028114655014561677550849 : Int) * 251758270505953537973270970058356413973603914380720995519524782546681447983847416241004177395450881 * 3983326785018358790693121 := rfl
  have hBridge15 : (q11EdgeS003G003082P07LogP4 * (q11EdgeS003G003082P07LogY ^ 2)) = N3.frac (119991274080548880804186312560900371433444937007074737672115519150300582337930920806789382028114655014561677550849) (1002835462256262207167925808061149446403573956320685144881880012334310338134702387169805725131014521513454471120106300089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002835462256262207167925808061149446403573956320685144881880012334310338134702387169805725131014521513454471120106300089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002835462256262207167925808061149446403573956320685144881880012334310338134702387169805725131014521513454471120106300089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119991274080548880804186312560900371433444937007074737672115519150300582337930920806789382028114655014561677550849 : Int) * 1002835462256262207167925808061149446403573956320685144881880012334310338134702387169805725131014521513454471120106300089601 = (119991274080548880804186312560900371433444937007074737672115519150300582337930920806789382028114655014561677550849 : Int) * 1002835462256262207167925808061149446403573956320685144881880012334310338134702387169805725131014521513454471120106300089601 := rfl
  have hBridge19 : (q11EdgeS003G003082P07LogP4 * (q11EdgeS003G003082P07LogY ^ 2)) = q11EdgeS003G003082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P07LogY ^ 2) 4 q11EdgeS003G003082P07LogP4 q11EdgeS003G003082P07LogP5 q11EdgeS003G003082P07LogP4_exact hBridge19
theorem q11EdgeS003G003082P07LogP6_exact : (q11EdgeS003G003082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P07LogP6 := by
  have hBridge1 : q11EdgeS003G003082P07LogP6 = N3.frac (4954269160681926320007815734364560197713566531428542644781397970329702045774489145415480420147927419482448284910615662420304773945607681) (3994621357771636630146419826623600669687492913794896622113850529697344362651683526138740996877529988714502864786678286169937736081046164767194334721) := rfl
  have hBridge2 : q11EdgeS003G003082P07LogP5 = N3.frac (119991274080548880804186312560900371433444937007074737672115519150300582337930920806789382028114655014561677550849) (1002835462256262207167925808061149446403573956320685144881880012334310338134702387169805725131014521513454471120106300089601) := rfl
  have hBridge3 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hInt4 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge8 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge10 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge9.trans hBridge8
  have hInt11 : (1002835462256262207167925808061149446403573956320685144881880012334310338134702387169805725131014521513454471120106300089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3994621357771636630146419826623600669687492913794896622113850529697344362651683526138740996877529988714502864786678286169937736081046164767194334721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119991274080548880804186312560900371433444937007074737672115519150300582337930920806789382028114655014561677550849 : Int) * (41288578679114428915969 : Int) * (3994621357771636630146419826623600669687492913794896622113850529697344362651683526138740996877529988714502864786678286169937736081046164767194334721 : Int) = (4954269160681926320007815734364560197713566531428542644781397970329702045774489145415480420147927419482448284910615662420304773945607681 : Int) * 1002835462256262207167925808061149446403573956320685144881880012334310338134702387169805725131014521513454471120106300089601 * 3983326785018358790693121 := rfl
  have hBridge15 : (q11EdgeS003G003082P07LogP5 * (q11EdgeS003G003082P07LogY ^ 2)) = N3.frac (4954269160681926320007815734364560197713566531428542644781397970329702045774489145415480420147927419482448284910615662420304773945607681) (3994621357771636630146419826623600669687492913794896622113850529697344362651683526138740996877529988714502864786678286169937736081046164767194334721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3994621357771636630146419826623600669687492913794896622113850529697344362651683526138740996877529988714502864786678286169937736081046164767194334721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3994621357771636630146419826623600669687492913794896622113850529697344362651683526138740996877529988714502864786678286169937736081046164767194334721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4954269160681926320007815734364560197713566531428542644781397970329702045774489145415480420147927419482448284910615662420304773945607681 : Int) * 3994621357771636630146419826623600669687492913794896622113850529697344362651683526138740996877529988714502864786678286169937736081046164767194334721 = (4954269160681926320007815734364560197713566531428542644781397970329702045774489145415480420147927419482448284910615662420304773945607681 : Int) * 3994621357771636630146419826623600669687492913794896622113850529697344362651683526138740996877529988714502864786678286169937736081046164767194334721 := rfl
  have hBridge19 : (q11EdgeS003G003082P07LogP5 * (q11EdgeS003G003082P07LogY ^ 2)) = q11EdgeS003G003082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P07LogY ^ 2) 5 q11EdgeS003G003082P07LogP5 q11EdgeS003G003082P07LogP6 q11EdgeS003G003082P07LogP5_exact hBridge19
def q11EdgeS003G003082P07LogPositive : QI := ⟨((268730816327 : Rat) / 549755813888), ((537461632657 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082P07LogPositive_exact : logPos q11EdgeS003G003082P07LogArgument q11EdgeS003G003082P07LogK = q11EdgeS003G003082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082P07LogArgument q11EdgeS003G003082P07LogK q11EdgeS003G003082P07LogDown q11EdgeS003G003082P07LogUp q11EdgeS003G003082P07LogY q11EdgeS003G003082P07LogH0 q11EdgeS003G003082P07LogP6 q11EdgeS003G003082P07LogPositive
    q11EdgeS003G003082P07LogDown_exact q11EdgeS003G003082P07LogUp_exact q11EdgeS003G003082P07LogY_exact q11EdgeS003G003082P07LogH0_exact q11EdgeS003G003082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P07LogDown = N3.frac (896315715713) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G003082P07LogUp = N3.frac (448157857857) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G003082P07LogY = N3.frac (-203195912063) (1995827343489) := rfl
  have hBridge7 : q11EdgeS003G003082P07LogH0 = N3.frac (55347714721521395349242741889102878975210601140484393203761290470264571469885225157359098275308323720166531744021348133187476) (55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055) := rfl
  have hBridge8 : q11EdgeS003G003082P07LogP6 = N3.frac (4954269160681926320007815734364560197713566531428542644781397970329702045774489145415480420147927419482448284910615662420304773945607681) (3994621357771636630146419826623600669687492913794896622113850529697344362651683526138740996877529988714502864786678286169937736081046164767194334721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (896315715713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896315715712 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1995827343489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1995827343488 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-203195912063 : Int) * 1 < (0 : Int) * 1995827343489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203195912062 rfl
  have hBridge16 : q11EdgeS003G003082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G003082P07LogY) = N3.frac (203195912063) (1995827343489) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-203195912063) (1995827343489))
  have hInt18 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-203195912063 : Int) * (55347714721521395349242741889102878975210601140484393203761290470264571469885225157359098275308323720166531744021348133187476 : Int) * (110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895 : Int) = (-11246429373442271982957785354539155094207024866247234270655394019239279780739176863777694670462525110854895603973859881265871585188922988 : Int) * 1995827343489 * 55155950424094421394235919443363219552196567597637682968503400678387068597408631294339314882205798683239995911605846504928055 := rfl
  have hBridge22 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogH0) = N3.frac (-11246429373442271982957785354539155094207024866247234270655394019239279780739176863777694670462525110854895603973859881265871585188922988) (110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11246429373442271982957785354539155094207024866247234270655394019239279780739176863777694670462525110854895603973859881265871585188922988 : Int) * (110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895 : Int) = (-22492858746884543965915570709078310188414049732494468541310788038478559561478353727555389340925050221709791207947719762531743170377845976 : Int) * 1 * 110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogH0)) = N3.frac (-22492858746884543965915570709078310188414049732494468541310788038478559561478353727555389340925050221709791207947719762531743170377845976) (110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3994621357771636630146419826623600669687492913794896622113850529697344362651683526138740996877529988714502864786678286169937736081046164767194334721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7972574532725787780256933095674300880894350349947780607118865794398666302489139359787027737445096321251998402674476286563026160215169152631281257202024105981569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203195912063 : Int) * (4954269160681926320007815734364560197713566531428542644781397970329702045774489145415480420147927419482448284910615662420304773945607681 : Int) * (7972574532725787780256933095674300880894350349947780607118865794398666302489139359787027737445096321251998402674476286563026160215169152631281257202024105981569 : Int) = (1006687240710357517633753323432648941118275758582254077017246387837320820010184297120591979051276553380862074672642629956346742592310791893573355903 : Int) * 1995827343489 * 3994621357771636630146419826623600669687492913794896622113850529697344362651683526138740996877529988714502864786678286169937736081046164767194334721 := rfl
  have hBridge32 : ((-q11EdgeS003G003082P07LogY) * q11EdgeS003G003082P07LogP6) = N3.frac (1006687240710357517633753323432648941118275758582254077017246387837320820010184297120591979051276553380862074672642629956346742592310791893573355903) (7972574532725787780256933095674300880894350349947780607118865794398666302489139359787027737445096321251998402674476286563026160215169152631281257202024105981569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1995827343489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-203195912063 : Int) * (-203195912063 : Int) * (3983326785018358790693121 : Int) = (41288578679114428915969 : Int) * 1995827343489 * 1995827343489 := rfl
  have hBridge37 : (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) = N3.frac (41288578679114428915969) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G003082P07LogY ^ 2) = (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogY) := pow_two q11EdgeS003G003082P07LogY
  have hBridge39 : (q11EdgeS003G003082P07LogY ^ 2) = N3.frac (41288578679114428915969) (3983326785018358790693121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3983326785018358790693121 - (41288578679114428915969 : Int) * 1) * (3983326785018358790693121 : Int) = (3942038206339244361777152 : Int) * 1 * 3983326785018358790693121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G003082P07LogY ^ 2)) = N3.frac (3942038206339244361777152) (3983326785018358790693121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7972574532725787780256933095674300880894350349947780607118865794398666302489139359787027737445096321251998402674476286563026160215169152631281257202024105981569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3983326785018358790693121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7889936002513400121813966400325170177983917713721342318068822629050542084176492379910983663768717116617041932542037159817646210091426713842492988471277810352128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3942038206339244361777152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1006687240710357517633753323432648941118275758582254077017246387837320820010184297120591979051276553380862074672642629956346742592310791893573355903 : Int) * 3983326785018358790693121 * (7889936002513400121813966400325170177983917713721342318068822629050542084176492379910983663768717116617041932542037159817646210091426713842492988471277810352128 : Int) = (1006687240710357517633753323432648941118275758582254077017246387837320820010184297120591979051276553380862074672642629956346742592310791893573355903 : Int) * 7972574532725787780256933095674300880894350349947780607118865794398666302489139359787027737445096321251998402674476286563026160215169152631281257202024105981569 * (3942038206339244361777152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G003082P07LogY) * q11EdgeS003G003082P07LogP6) / ((1 : Rat) - (q11EdgeS003G003082P07LogY ^ 2))) = N3.frac (1006687240710357517633753323432648941118275758582254077017246387837320820010184297120591979051276553380862074672642629956346742592310791893573355903) (7889936002513400121813966400325170177983917713721342318068822629050542084176492379910983663768717116617041932542037159817646210091426713842492988471277810352128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7889936002513400121813966400325170177983917713721342318068822629050542084176492379910983663768717116617041932542037159817646210091426713842492988471277810352128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3944968001256700060906983200162585088991958856860671159034411314525271042088246189955491831884358558308520966271018579908823105045713356921246494235638905176064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1006687240710357517633753323432648941118275758582254077017246387837320820010184297120591979051276553380862074672642629956346742592310791893573355903 : Int) * (3944968001256700060906983200162585088991958856860671159034411314525271042088246189955491831884358558308520966271018579908823105045713356921246494235638905176064 : Int) = (1006687240710357517633753323432648941118275758582254077017246387837320820010184297120591979051276553380862074672642629956346742592310791893573355903 : Int) * 1 * 7889936002513400121813966400325170177983917713721342318068822629050542084176492379910983663768717116617041932542037159817646210091426713842492988471277810352128 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G003082P07LogY) * q11EdgeS003G003082P07LogP6) / ((1 : Rat) - (q11EdgeS003G003082P07LogY ^ 2)))) = N3.frac (1006687240710357517633753323432648941118275758582254077017246387837320820010184297120591979051276553380862074672642629956346742592310791893573355903) (3944968001256700060906983200162585088991958856860671159034411314525271042088246189955491831884358558308520966271018579908823105045713356921246494235638905176064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G003082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G003082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G003082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G003082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((448157857857 : Int) * 1099511627776 - (896315715713 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G003082P07LogUp - q11EdgeS003G003082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (896315715713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (896315715713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (896315715713 : Int) = (1 : Int) * 1099511627776 * (896315715713 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G003082P07LogUp - q11EdgeS003G003082P07LogDown) / q11EdgeS003G003082P07LogDown) = N3.frac (1) (896315715713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3944968001256700060906983200162585088991958856860671159034411314525271042088246189955491831884358558308520966271018579908823105045713356921246494235638905176064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19724840006283500304534916000812925444959794284303355795172056572626355210441230949777459159421792791542604831355092899544115525228566784606232471178194525880320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22492858746884543965915570709078310188414049732494468541310788038478559561478353727555389340925050221709791207947719762531743170377845976 : Int) * 3944968001256700060906983200162585088991958856860671159034411314525271042088246189955491831884358558308520966271018579908823105045713356921246494235638905176064 - (1006687240710357517633753323432648941118275758582254077017246387837320820010184297120591979051276553380862074672642629956346742592310791893573355903 : Int) * 110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895) * (19724840006283500304534916000812925444959794284303355795172056572626355210441230949777459159421792791542604831355092899544115525228566784606232471178194525880320 : Int) = (-4030350388641884858687934493262416970526165446487737537792042100461877209645147519205492449171522462694993807060005820835509978354107895363751318097196280049531 : Int) * 110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895 * 3944968001256700060906983200162585088991958856860671159034411314525271042088246189955491831884358558308520966271018579908823105045713356921246494235638905176064 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P07LogY) * q11EdgeS003G003082P07LogP6) / ((1 : Rat) - (q11EdgeS003G003082P07LogY ^ 2))))) = N3.frac (-4030350388641884858687934493262416970526165446487737537792042100461877209645147519205492449171522462694993807060005820835509978354107895363751318097196280049531) (19724840006283500304534916000812925444959794284303355795172056572626355210441230949777459159421792791542604831355092899544115525228566784606232471178194525880320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G003082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19724840006283500304534916000812925444959794284303355795172056572626355210441230949777459159421792791542604831355092899544115525228566784606232471178194525880320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1881107330921506910756579971391003174301127842359862880246358544600139161152003378846879878942660597948322756896504678682719757578713110409377333753413632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4030350388641884858687934493262416970526165446487737537792042100461877209645147519205492449171522462694993807060005820835509978354107895363751318097196280049531 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 19724840006283500304534916000812925444959794284303355795172056572626355210441230949777459159421792791542604831355092899544115525228566784606232471178194525880320) * (1881107330921506910756579971391003174301127842359862880246358544600139161152003378846879878942660597948322756896504678682719757578713110409377333753413632000000000000000000000 : Int) = (919520077582315187306291441581969955210996526419469471914008822886810626074027182579130192567287425768051822387822765746384008463506840977042143590754143394122743018633975669 : Int) * 19724840006283500304534916000812925444959794284303355795172056572626355210441230949777459159421792791542604831355092899544115525228566784606232471178194525880320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P07LogY) * q11EdgeS003G003082P07LogP6) / ((1 : Rat) - (q11EdgeS003G003082P07LogY ^ 2))))) + ((q11EdgeS003G003082P07LogK : Rat) * L2.lo)) = N3.frac (919520077582315187306291441581969955210996526419469471914008822886810626074027182579130192567287425768051822387822765746384008463506840977042143590754143394122743018633975669) (1881107330921506910756579971391003174301127842359862880246358544600139161152003378846879878942660597948322756896504678682719757578713110409377333753413632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3944968001256700060906983200162585088991958856860671159034411314525271042088246189955491831884358558308520966271018579908823105045713356921246494235638905176064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6574946668761166768178305333604308481653264761434451931724018857542118403480410316592486386473930930514201610451697633181371841742855594868744157059398175293440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22492858746884543965915570709078310188414049732494468541310788038478559561478353727555389340925050221709791207947719762531743170377845976 : Int) * 3944968001256700060906983200162585088991958856860671159034411314525271042088246189955491831884358558308520966271018579908823105045713356921246494235638905176064 + (1006687240710357517633753323432648941118275758582254077017246387837320820010184297120591979051276553380862074672642629956346742592310791893573355903 : Int) * 110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895) * (6574946668761166768178305333604308481653264761434451931724018857542118403480410316592486386473930930514201610451697633181371841742855594868744157059398175293440 : Int) = (-1343450129543939328760276972695359812430612985692184926735406519897234915255591437001796868733438847634827013842065733362927850684848142645942736726086848830167 : Int) * 110081754012531351989762402679591018070590739683137231430949321834007823576056081825580706464725082142562415227695517493971655357717683895 * 3944968001256700060906983200162585088991958856860671159034411314525271042088246189955491831884358558308520966271018579908823105045713356921246494235638905176064 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P07LogY) * q11EdgeS003G003082P07LogP6) / ((1 : Rat) - (q11EdgeS003G003082P07LogY ^ 2))))) = N3.frac (-1343450129543939328760276972695359812430612985692184926735406519897234915255591437001796868733438847634827013842065733362927850684848142645942736726086848830167) (6574946668761166768178305333604308481653264761434451931724018857542118403480410316592486386473930930514201610451697633181371841742855594868744157059398175293440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6574946668761166768178305333604308481653264761434451931724018857542118403480410316592486386473930930514201610451697633181371841742855594868744157059398175293440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (896315715713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6574946668761166768178305333604308481653264761434451931724018857542118403480410316592486386473930930514201610451697633181371841742855594868744157059398175293440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1343450129543939328760276972695359812430612985692184926735406519897234915255591437001796868733438847634827013842065733362927850684848142645942736726086848830167 : Int) * 896315715713 + (1 : Int) * 6574946668761166768178305333604308481653264761434451931724018857542118403480410316592486386473930930514201610451697633181371841742855594868744157059398175293440) * (6574946668761166768178305333604308481653264761434451931724018857542118403480410316592486386473930930514201610451697633181371841742855594868744157059398175293440 : Int) = (-1343450129536603803394049362614844801772569233907170123398259968637293514128641543682158780741541339011706412545647302401795638071690842097483982654350359747287 : Int) * 6574946668761166768178305333604308481653264761434451931724018857542118403480410316592486386473930930514201610451697633181371841742855594868744157059398175293440 * 896315715713 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P07LogY) * q11EdgeS003G003082P07LogP6) / ((1 : Rat) - (q11EdgeS003G003082P07LogY ^ 2))))) + ((q11EdgeS003G003082P07LogUp - q11EdgeS003G003082P07LogDown) / q11EdgeS003G003082P07LogDown)) = N3.frac (-1343450129536603803394049362614844801772569233907170123398259968637293514128641543682158780741541339011706412545647302401795638071690842097483982654350359747287) (6574946668761166768178305333604308481653264761434451931724018857542118403480410316592486386473930930514201610451697633181371841742855594868744157059398175293440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G003082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6574946668761166768178305333604308481653264761434451931724018857542118403480410316592486386473930930514201610451697633181371841742855594868744157059398175293440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (627035776973835636918859990463667724767042614119954293415452848200046387050667792948959959647553532649440918965501559560906585859571036803125777917804544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1343450129536603803394049362614844801772569233907170123398259968637293514128641543682158780741541339011706412545647302401795638071690842097483982654350359747287 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6574946668761166768178305333604308481653264761434451931724018857542118403480410316592486386473930930514201610451697633181371841742855594868744157059398175293440) * (627035776973835636918859990463667724767042614119954293415452848200046387050667792948959959647553532649440918965501559560906585859571036803125777917804544000000000000000000000 : Int) = (306506692528457983238675746660446273265401573105979166121777189366273988517646351328931893354152026946743618828577109990897790576829654528753691140415189559575167538523661017 : Int) * 6574946668761166768178305333604308481653264761434451931724018857542118403480410316592486386473930930514201610451697633181371841742855594868744157059398175293440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P07LogY) * q11EdgeS003G003082P07LogP6) / ((1 : Rat) - (q11EdgeS003G003082P07LogY ^ 2))))) + ((q11EdgeS003G003082P07LogUp - q11EdgeS003G003082P07LogDown) / q11EdgeS003G003082P07LogDown)) + ((q11EdgeS003G003082P07LogK : Rat) * L2.hi)) = N3.frac (306506692528457983238675746660446273265401573105979166121777189366273988517646351328931893354152026946743618828577109990897790576829654528753691140415189559575167538523661017) (627035776973835636918859990463667724767042614119954293415452848200046387050667792948959959647553532649440918965501559560906585859571036803125777917804544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1881107330921506910756579971391003174301127842359862880246358544600139161152003378846879878942660597948322756896504678682719757578713110409377333753413632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (537461632654 : Int) * 1881107330921506910756579971391003174301127842359862880246358544600139161152003378846879878942660597948322756896504678682719757578713110409377333753413632000000000000000000000 ≤ (919520077582315187306291441581969955210996526419469471914008822886810626074027182579130192567287425768051822387822765746384008463506840977042143590754143394122743018633975669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 763815648651489822524220519987898710244424225732206030848765727349548335282040345542293691185994607420505615632785766287929179080681434571261286188475359960382487760568582144 rfl
  have hInt115 : (919520077582315187306291441581969955210996526419469471914008822886810626074027182579130192567287425768051822387822765746384008463506840977042143590754143394122743018633975669 : Int) * 1099511627776 < ((537461632654 : Int)+1) * 1881107330921506910756579971391003174301127842359862880246358544600139161152003378846879878942660597948322756896504678682719757578713110409377333753413632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1117291682270017088232359451403104464056703616627656849397592817250590825869963033304586187756665990527817141263718912394790578498031675838116047564938272039617512239431417855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P07LogY) * q11EdgeS003G003082P07LogP6) / ((1 : Rat) - (q11EdgeS003G003082P07LogY ^ 2))))) + ((q11EdgeS003G003082P07LogK : Rat) * L2.lo))) = N3.frac (537461632654) 1099511627776 := root129_rdn_cert (537461632654 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (627035776973835636918859990463667724767042614119954293415452848200046387050667792948959959647553532649440918965501559560906585859571036803125777917804544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((537461632657 : Int)-1) * 627035776973835636918859990463667724767042614119954293415452848200046387050667792948959959647553532649440918965501559560906585859571036803125777917804544000000000000000000000 < (306506692528457983238675746660446273265401573105979166121777189366273988517646351328931893354152026946743618828577109990897790576829654528753691140415189559575167538523661017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121581940972374656400032069447023862429383933732192228915848911859264456556902075919331602454973987938237770506742153184034856359057698542952463788504123310065712692505608191 rfl
  have hInt119 : (306506692528457983238675746660446273265401573105979166121777189366273988517646351328931893354152026946743618828577109990897790576829654528753691140415189559575167538523661017 : Int) * 1099511627776 ≤ (537461632657 : Int) * 627035776973835636918859990463667724767042614119954293415452848200046387050667792948959959647553532649440918965501559560906585859571036803125777917804544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505453836001460980518827921016643862337658680387762064499603936340781930493765717029628357192579544711203148458759406376871729500513338260173314129300420689934287307494391808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P07LogY) * q11EdgeS003G003082P07LogP6) / ((1 : Rat) - (q11EdgeS003G003082P07LogY ^ 2))))) + ((q11EdgeS003G003082P07LogUp - q11EdgeS003G003082P07LogDown) / q11EdgeS003G003082P07LogDown)) + ((q11EdgeS003G003082P07LogK : Rat) * L2.hi))) = N3.frac (537461632657) 1099511627776 := root129_rup_cert (537461632657 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G003082P07LogPositive.lo = N3.frac (268730816327) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G003082P07LogPositive.hi = N3.frac (537461632657) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (537461632654 : Int) * 549755813888 = (268730816327 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P07LogY) * q11EdgeS003G003082P07LogP6) / ((1 : Rat) - (q11EdgeS003G003082P07LogY ^ 2))))) + ((q11EdgeS003G003082P07LogK : Rat) * L2.lo))) = q11EdgeS003G003082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (537461632657 : Int) * 1099511627776 = (537461632657 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G003082P07LogY * q11EdgeS003G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P07LogY) * q11EdgeS003G003082P07LogP6) / ((1 : Rat) - (q11EdgeS003G003082P07LogY ^ 2))))) + ((q11EdgeS003G003082P07LogUp - q11EdgeS003G003082P07LogDown) / q11EdgeS003G003082P07LogDown)) + ((q11EdgeS003G003082P07LogK : Rat) * L2.hi))) = q11EdgeS003G003082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G003082P07LogValue : QI := ⟨((268730816327 : Rat) / 549755813888), ((537461632657 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082P07LogValue_exact : logI q11EdgeS003G003082P07LogArgument = q11EdgeS003G003082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082P07LogArgument q11EdgeS003G003082P07LogK q11EdgeS003G003082P07LogPositive q11EdgeS003G003082P07LogValue q11EdgeS003G003082P07LogK_exact q11EdgeS003G003082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P07LogArgument = N3.frac (2532890131685658402418710861956072689849) (1553549772052668100363764273049594140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1553549772052668100363764273049594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1553549772052668100363764273049594140624 rfl
  have hInt7 : (0 : Int) * 1553549772052668100363764273049594140625 < (2532890131685658402418710861956072689849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532890131685658402418710861956072689848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P07LogPositive.lo = N3.frac (268730816327) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G003082P07LogPositive.hi = N3.frac (537461632657) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G003082P07LogValue.lo = N3.frac (268730816327) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G003082P07LogValue.hi = N3.frac (537461632657) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (268730816327 : Int) * 549755813888 = (268730816327 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G003082P07LogPositive.lo = q11EdgeS003G003082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (537461632657 : Int) * 1099511627776 = (537461632657 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G003082P07LogPositive.hi = q11EdgeS003G003082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082P07AtanMagnitude : Rat := ((49605057414628008043 : Rat) / 8498729939062500000)
def q11EdgeS003G003082P07AtanReduced : Rat := ((8498729939062500000 : Rat) / 49605057414628008043)
def q11EdgeS003G003082P07AtanRatio : Rat := ((-15610137658378008043 : Rat) / 206918959597574532172)
def q11EdgeS003G003082P07AtanDown : Rat := ((-10368508461 : Rat) / 137438953472)
def q11EdgeS003G003082P07AtanUp : Rat := ((-82948067687 : Rat) / 1099511627776)
def q11EdgeS003G003082P07AtanIndex : Nat := 1
theorem q11EdgeS003G003082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082P07AtanArgument = q11EdgeS003G003082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082P07AtanArgument = N3.frac (49605057414628008043) (8498729939062500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8498729939062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8498729939062499999 rfl
  have hInt5 : (0 : Int) * 8498729939062500000 ≤ (49605057414628008043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49605057414628008043 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082P07AtanMagnitude = N3.frac (49605057414628008043) (8498729939062500000) := rfl
  have hInt8 : (8498729939062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8498729939062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49605057414628008043 : Int) * 8498729939062500000 = (49605057414628008043 : Int) * 8498729939062500000 := rfl
  have hBridge11 : q11EdgeS003G003082P07AtanArgument = q11EdgeS003G003082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082P07AtanMagnitude = q11EdgeS003G003082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G003082P07AtanMagnitude = N3.frac (49605057414628008043) (8498729939062500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8498729939062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8498729939062499999 rfl
  have hInt5 : (1 : Int) * 8498729939062500000 < (49605057414628008043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41106327475565508042 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8498729939062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49605057414628008043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49605057414628008043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8498729939062500000 * (49605057414628008043 : Int) = (8498729939062500000 : Int) * 1 * (49605057414628008043 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082P07AtanMagnitude) = N3.frac (8498729939062500000) (49605057414628008043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082P07AtanReduced = N3.frac (8498729939062500000) (49605057414628008043) := rfl
  have hInt14 : (49605057414628008043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49605057414628008043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8498729939062500000 : Int) * 49605057414628008043 = (8498729939062500000 : Int) * 49605057414628008043 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082P07AtanMagnitude) = q11EdgeS003G003082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082P07AtanIndex_exact : atIdx q11EdgeS003G003082P07AtanReduced = q11EdgeS003G003082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G003082P07AtanReduced = N3.frac (8498729939062500000) (49605057414628008043) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (49605057414628008043 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49605057414628008042 rfl
  have hInt12 : (1 : Int) * 49605057414628008043 ≤ (8498729939062500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18384782097871991957 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G003082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (49605057414628008043 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49605057414628008042 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (8498729939062500000 : Int) * 8 < (3 : Int) * 49605057414628008043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80825332731384024128 rfl
  have hBridge25 : q11EdgeS003G003082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G003082P07AtanIndex]
theorem q11EdgeS003G003082P07AtanRatio_exact : (q11EdgeS003G003082P07AtanReduced - (q11EdgeS003G003082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082P07AtanReduced * ((q11EdgeS003G003082P07AtanIndex : Rat) / 4)) = q11EdgeS003G003082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G003082P07AtanReduced = N3.frac (8498729939062500000) (49605057414628008043) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G003082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G003082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G003082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49605057414628008043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198420229658512032172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8498729939062500000 : Int) * 4 - (1 : Int) * 49605057414628008043) * (198420229658512032172 : Int) = (-15610137658378008043 : Int) * 49605057414628008043 * 4 := rfl
  have hBridge16 : (q11EdgeS003G003082P07AtanReduced - ((q11EdgeS003G003082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-15610137658378008043) (198420229658512032172) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49605057414628008043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49605057414628008043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8498729939062500000 : Int) * (1 : Int) * (49605057414628008043 : Int) = (2124682484765625000 : Int) * 49605057414628008043 * 4 := rfl
  have hBridge22 : (q11EdgeS003G003082P07AtanReduced * ((q11EdgeS003G003082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2124682484765625000) (49605057414628008043) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49605057414628008043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49605057414628008043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 49605057414628008043 + (2124682484765625000 : Int) * 1) * (49605057414628008043 : Int) = (51729739899393633043 : Int) * 1 * 49605057414628008043 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082P07AtanReduced * ((q11EdgeS003G003082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (51729739899393633043) (49605057414628008043) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (198420229658512032172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49605057414628008043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (206918959597574532172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51729739899393633043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-15610137658378008043 : Int) * 49605057414628008043 * (206918959597574532172 : Int) = (-15610137658378008043 : Int) * 198420229658512032172 * (51729739899393633043 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P07AtanReduced - ((q11EdgeS003G003082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P07AtanReduced * ((q11EdgeS003G003082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-15610137658378008043) (206918959597574532172) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082P07AtanRatio = N3.frac (-15610137658378008043) (206918959597574532172) := rfl
  have hInt35 : (206918959597574532172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (206918959597574532172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-15610137658378008043 : Int) * 206918959597574532172 = (-15610137658378008043 : Int) * 206918959597574532172 := rfl
  have hBridge38 : ((q11EdgeS003G003082P07AtanReduced - ((q11EdgeS003G003082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P07AtanReduced * ((q11EdgeS003G003082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082P07AtanDown_exact : rdn q11EdgeS003G003082P07AtanRatio = q11EdgeS003G003082P07AtanDown := by
  have hBridge1 : q11EdgeS003G003082P07AtanRatio = N3.frac (-15610137658378008043) (206918959597574532172) := rfl
  have hInt2 : 0 < (206918959597574532172 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-82948067688 : Int) * 206918959597574532172 ≤ (-15610137658378008043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59508907948639455968 rfl
  have hInt4 : (-15610137658378008043 : Int) * 1099511627776 < ((-82948067688 : Int)+1) * 206918959597574532172 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147410051648935076203 rfl
  have hBridge5 : (rdn q11EdgeS003G003082P07AtanRatio) = N3.frac (-82948067688) 1099511627776 := root129_rdn_cert (-82948067688 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82948067688 : Int) * 137438953472 = (-10368508461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082P07AtanRatio) = q11EdgeS003G003082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082P07AtanUp_exact : rup q11EdgeS003G003082P07AtanRatio = q11EdgeS003G003082P07AtanUp := by
  have hBridge1 : q11EdgeS003G003082P07AtanRatio = N3.frac (-15610137658378008043) (206918959597574532172) := rfl
  have hInt2 : 0 < (206918959597574532172 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-82948067687 : Int)-1) * 206918959597574532172 < (-15610137658378008043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59508907948639455967 rfl
  have hInt4 : (-15610137658378008043 : Int) * 1099511627776 ≤ (-82948067687 : Int) * 206918959597574532172 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147410051648935076204 rfl
  have hBridge5 : (rup q11EdgeS003G003082P07AtanRatio) = N3.frac (-82948067687) 1099511627776 := root129_rup_cert (-82948067687 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P07AtanUp = N3.frac (-82948067687) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82948067687 : Int) * 1099511627776 = (-82948067687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082P07AtanRatio) = q11EdgeS003G003082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082P07AtanH0 : Rat := ((924138891116959149698443299197235073042976581990809118389656151385120663071853808594396302218859077671514611588293 : Rat) / (385 * 2 ^ 370))
def q11EdgeS003G003082P07AtanH1 : Rat := ((48849475610141991227510719497767175670643087724852148241791552726500153082123527784755382921 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS003G003082P07AtanH2 : Rat := ((516878501302466787076866478582368050726439965540191954874294359483253 : Rat) / (385 * 2 ^ 222))
def q11EdgeS003G003082P07AtanH3 : Rat := ((3907638031649751662290423634972231559643797111 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G003082P07AtanH4 : Rat := ((206816571536911932105935 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G003082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P07AtanP1 : Rat := ((107505967705828588521 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G003082P07AtanP2 : Rat := ((11557533092366659388584405987547132967441 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G003082P07AtanP3 : Rat := ((1242503779387015305499302842456348626203938185816187279344761 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G003082P07AtanP4 : Rat := ((133576571181150436498247957579714948789663697263418021705230547422594794366088481 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G003082P07AtanP5 : Rat := ((14360278547656072544482538879903632941949561024831132902360391546802429827674732368204602492026926601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G003082P07AtanP6 : Rat := ((1543815641791016800377227373925628330170227995116319342505883244588018251310274420830841455702250770161772926109498147121 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G003082P07AtanH6_exact : hsum (-q11EdgeS003G003082P07AtanDown ^ 2) 6 0 = q11EdgeS003G003082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge8 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (-107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082P07AtanH5_exact : hsum (-q11EdgeS003G003082P07AtanDown ^ 2) 5 1 = q11EdgeS003G003082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge8 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (-107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-107505967705828588521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH6)) = q11EdgeS003G003082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P07AtanDown ^ 2) 5 0 q11EdgeS003G003082P07AtanH6 q11EdgeS003G003082P07AtanH5 q11EdgeS003G003082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d97f2bc7f5844046 : q11EdgeS003G003082P07AtanH4 = N3.frac (206816571536911932105935) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanH4_exact : hsum (-q11EdgeS003G003082P07AtanDown ^ 2) 4 2 = q11EdgeS003G003082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge8 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (-107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P07AtanH4 = N3.frac (206816571536911932105935) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d97f2bc7f5844046
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-107505967705828588521 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-107505967705828588521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH5) = N3.frac (-107505967705828588521) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-107505967705828588521 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206816571536911932105935 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH5)) = N3.frac (206816571536911932105935) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206816571536911932105935 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206816571536911932105935 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH5)) = q11EdgeS003G003082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P07AtanDown ^ 2) 4 1 q11EdgeS003G003082P07AtanH5 q11EdgeS003G003082P07AtanH4 q11EdgeS003G003082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_00a3a3381779a545 : q11EdgeS003G003082P07AtanH3 = N3.frac (3907638031649751662290423634972231559643797111) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanH3_exact : hsum (-q11EdgeS003G003082P07AtanDown ^ 2) 3 3 = q11EdgeS003G003082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge8 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (-107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P07AtanH3 = N3.frac (3907638031649751662290423634972231559643797111) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_00a3a3381779a545
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P07AtanH4 = N3.frac (206816571536911932105935) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d97f2bc7f5844046
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-107505967705828588521 : Int) * (206816571536911932105935 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-2470446184519715802837540144840009344108015 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH4) = N3.frac (-2470446184519715802837540144840009344108015) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-2470446184519715802837540144840009344108015 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3907638031649751662290423634972231559643797111 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH4)) = N3.frac (3907638031649751662290423634972231559643797111) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3907638031649751662290423634972231559643797111 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3907638031649751662290423634972231559643797111 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH4)) = q11EdgeS003G003082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P07AtanDown ^ 2) 3 2 q11EdgeS003G003082P07AtanH4 q11EdgeS003G003082P07AtanH3 q11EdgeS003G003082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_408a867495ec124d : q11EdgeS003G003082P07AtanH2 = N3.frac (516878501302466787076866478582368050726439965540191954874294359483253) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanH2_exact : hsum (-q11EdgeS003G003082P07AtanDown ^ 2) 2 4 = q11EdgeS003G003082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge8 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (-107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P07AtanH2 = N3.frac (516878501302466787076866478582368050726439965540191954874294359483253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_408a867495ec124d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P07AtanH3 = N3.frac (3907638031649751662290423634972231559643797111) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_00a3a3381779a545
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-107505967705828588521 : Int) * (3907638031649751662290423634972231559643797111 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-420094408036605794094712368551967948215012918742813077390027562831 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH3) = N3.frac (-420094408036605794094712368551967948215012918742813077390027562831) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-420094408036605794094712368551967948215012918742813077390027562831 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (516878501302466787076866478582368050726439965540191954874294359483253 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH3)) = N3.frac (516878501302466787076866478582368050726439965540191954874294359483253) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (516878501302466787076866478582368050726439965540191954874294359483253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (516878501302466787076866478582368050726439965540191954874294359483253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH3)) = q11EdgeS003G003082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P07AtanDown ^ 2) 2 3 q11EdgeS003G003082P07AtanH3 q11EdgeS003G003082P07AtanH2 q11EdgeS003G003082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_acae0be02bdcca6f : q11EdgeS003G003082P07AtanH1 = N3.frac (48849475610141991227510719497767175670643087724852148241791552726500153082123527784755382921) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanH1_exact : hsum (-q11EdgeS003G003082P07AtanDown ^ 2) 1 5 = q11EdgeS003G003082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge8 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (-107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P07AtanH1 = N3.frac (48849475610141991227510719497767175670643087724852148241791552726500153082123527784755382921) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_acae0be02bdcca6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P07AtanH2 = N3.frac (516878501302466787076866478582368050726439965540191954874294359483253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_408a867495ec124d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-107505967705828588521 : Int) * (516878501302466787076866478582368050726439965540191954874294359483253 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-55567523468860074441251626527828776552623499244814263046858945363215647810587235927538813 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH2) = N3.frac (-55567523468860074441251626527828776552623499244814263046858945363215647810587235927538813) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-55567523468860074441251626527828776552623499244814263046858945363215647810587235927538813 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48849475610141991227510719497767175670643087724852148241791552726500153082123527784755382921 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH2)) = N3.frac (48849475610141991227510719497767175670643087724852148241791552726500153082123527784755382921) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48849475610141991227510719497767175670643087724852148241791552726500153082123527784755382921 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48849475610141991227510719497767175670643087724852148241791552726500153082123527784755382921 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH2)) = q11EdgeS003G003082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P07AtanDown ^ 2) 1 4 q11EdgeS003G003082P07AtanH2 q11EdgeS003G003082P07AtanH1 q11EdgeS003G003082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d71f1e0bcf85d0b2 : q11EdgeS003G003082P07AtanH0 = N3.frac (924138891116959149698443299197235073042976581990809118389656151385120663071853808594396302218859077671514611588293) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanH0_exact : hsum (-q11EdgeS003G003082P07AtanDown ^ 2) 0 6 = q11EdgeS003G003082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge8 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (-107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P07AtanH0 = N3.frac (924138891116959149698443299197235073042976581990809118389656151385120663071853808594396302218859077671514611588293) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d71f1e0bcf85d0b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P07AtanH1 = N3.frac (48849475610141991227510719497767175670643087724852148241791552726500153082123527784755382921) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_acae0be02bdcca6f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-107505967705828588521 : Int) * (48849475610141991227510719497767175670643087724852148241791552726500153082123527784755382921 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-1750536715796862064705531280993156629612506090806907437986241231737422989329424156732390904352135811795433349947 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH1) = N3.frac (-1750536715796862064705531280993156629612506090806907437986241231737422989329424156732390904352135811795433349947) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-1750536715796862064705531280993156629612506090806907437986241231737422989329424156732390904352135811795433349947 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (924138891116959149698443299197235073042976581990809118389656151385120663071853808594396302218859077671514611588293 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH1)) = N3.frac (924138891116959149698443299197235073042976581990809118389656151385120663071853808594396302218859077671514611588293) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (924138891116959149698443299197235073042976581990809118389656151385120663071853808594396302218859077671514611588293 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (924138891116959149698443299197235073042976581990809118389656151385120663071853808594396302218859077671514611588293 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P07AtanDown ^ 2)) * q11EdgeS003G003082P07AtanH1)) = q11EdgeS003G003082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P07AtanDown ^ 2) 0 5 q11EdgeS003G003082P07AtanH1 q11EdgeS003G003082P07AtanH0 q11EdgeS003G003082P07AtanH1_exact hBridge33
theorem q11EdgeS003G003082P07AtanP0_exact : (q11EdgeS003G003082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G003082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4df6a746a347f6c3 : q11EdgeS003G003082P07AtanP1 = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanP1_exact : (q11EdgeS003G003082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G003082P07AtanP1 = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4df6a746a347f6c3
  have hBridge2 : q11EdgeS003G003082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge10 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (107505967705828588521 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P07AtanP0 * (q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107505967705828588521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (107505967705828588521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P07AtanP0 * (q11EdgeS003G003082P07AtanDown ^ 2)) = q11EdgeS003G003082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P07AtanDown ^ 2) 0 q11EdgeS003G003082P07AtanP0 q11EdgeS003G003082P07AtanP1 q11EdgeS003G003082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c9241e49525ad08e : q11EdgeS003G003082P07AtanP2 = N3.frac (11557533092366659388584405987547132967441) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanP2_exact : (q11EdgeS003G003082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G003082P07AtanP2 = N3.frac (11557533092366659388584405987547132967441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c9241e49525ad08e
  have hBridge2 : q11EdgeS003G003082P07AtanP1 = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4df6a746a347f6c3
  have hBridge3 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge10 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107505967705828588521 : Int) * (107505967705828588521 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (11557533092366659388584405987547132967441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P07AtanP1 * (q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (11557533092366659388584405987547132967441) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11557533092366659388584405987547132967441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (11557533092366659388584405987547132967441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P07AtanP1 * (q11EdgeS003G003082P07AtanDown ^ 2)) = q11EdgeS003G003082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P07AtanDown ^ 2) 1 q11EdgeS003G003082P07AtanP1 q11EdgeS003G003082P07AtanP2 q11EdgeS003G003082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a38243e49e32ecae : q11EdgeS003G003082P07AtanP3 = N3.frac (1242503779387015305499302842456348626203938185816187279344761) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanP3_exact : (q11EdgeS003G003082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G003082P07AtanP3 = N3.frac (1242503779387015305499302842456348626203938185816187279344761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a38243e49e32ecae
  have hBridge2 : q11EdgeS003G003082P07AtanP2 = N3.frac (11557533092366659388584405987547132967441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c9241e49525ad08e
  have hBridge3 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge10 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11557533092366659388584405987547132967441 : Int) * (107505967705828588521 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1242503779387015305499302842456348626203938185816187279344761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P07AtanP2 * (q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (1242503779387015305499302842456348626203938185816187279344761) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1242503779387015305499302842456348626203938185816187279344761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1242503779387015305499302842456348626203938185816187279344761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P07AtanP2 * (q11EdgeS003G003082P07AtanDown ^ 2)) = q11EdgeS003G003082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P07AtanDown ^ 2) 2 q11EdgeS003G003082P07AtanP2 q11EdgeS003G003082P07AtanP3 q11EdgeS003G003082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c40ca19adc2a579 : q11EdgeS003G003082P07AtanP4 = N3.frac (133576571181150436498247957579714948789663697263418021705230547422594794366088481) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanP4_exact : (q11EdgeS003G003082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G003082P07AtanP4 = N3.frac (133576571181150436498247957579714948789663697263418021705230547422594794366088481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7c40ca19adc2a579
  have hBridge2 : q11EdgeS003G003082P07AtanP3 = N3.frac (1242503779387015305499302842456348626203938185816187279344761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a38243e49e32ecae
  have hBridge3 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge10 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1242503779387015305499302842456348626203938185816187279344761 : Int) * (107505967705828588521 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (133576571181150436498247957579714948789663697263418021705230547422594794366088481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P07AtanP3 * (q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (133576571181150436498247957579714948789663697263418021705230547422594794366088481) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133576571181150436498247957579714948789663697263418021705230547422594794366088481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (133576571181150436498247957579714948789663697263418021705230547422594794366088481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P07AtanP3 * (q11EdgeS003G003082P07AtanDown ^ 2)) = q11EdgeS003G003082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P07AtanDown ^ 2) 3 q11EdgeS003G003082P07AtanP3 q11EdgeS003G003082P07AtanP4 q11EdgeS003G003082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2ccb5f0504bf39e3 : q11EdgeS003G003082P07AtanP5 = N3.frac (14360278547656072544482538879903632941949561024831132902360391546802429827674732368204602492026926601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanP5_exact : (q11EdgeS003G003082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G003082P07AtanP5 = N3.frac (14360278547656072544482538879903632941949561024831132902360391546802429827674732368204602492026926601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2ccb5f0504bf39e3
  have hBridge2 : q11EdgeS003G003082P07AtanP4 = N3.frac (133576571181150436498247957579714948789663697263418021705230547422594794366088481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7c40ca19adc2a579
  have hBridge3 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge10 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133576571181150436498247957579714948789663697263418021705230547422594794366088481 : Int) * (107505967705828588521 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (14360278547656072544482538879903632941949561024831132902360391546802429827674732368204602492026926601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P07AtanP4 * (q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (14360278547656072544482538879903632941949561024831132902360391546802429827674732368204602492026926601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14360278547656072544482538879903632941949561024831132902360391546802429827674732368204602492026926601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (14360278547656072544482538879903632941949561024831132902360391546802429827674732368204602492026926601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P07AtanP4 * (q11EdgeS003G003082P07AtanDown ^ 2)) = q11EdgeS003G003082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P07AtanDown ^ 2) 4 q11EdgeS003G003082P07AtanP4 q11EdgeS003G003082P07AtanP5 q11EdgeS003G003082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fb9f4612973db1b6 : q11EdgeS003G003082P07AtanP6 = N3.frac (1543815641791016800377227373925628330170227995116319342505883244588018251310274420830841455702250770161772926109498147121) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanP6_exact : (q11EdgeS003G003082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G003082P07AtanP6 = N3.frac (1543815641791016800377227373925628330170227995116319342505883244588018251310274420830841455702250770161772926109498147121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_fb9f4612973db1b6
  have hBridge2 : q11EdgeS003G003082P07AtanP5 = N3.frac (14360278547656072544482538879903632941949561024831132902360391546802429827674732368204602492026926601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2ccb5f0504bf39e3
  have hBridge3 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10368508461 : Int) * (-10368508461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (107505967705828588521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P07AtanDown ^ 2) = (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanDown) := pow_two q11EdgeS003G003082P07AtanDown
  have hBridge10 : (q11EdgeS003G003082P07AtanDown ^ 2) = N3.frac (107505967705828588521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14360278547656072544482538879903632941949561024831132902360391546802429827674732368204602492026926601 : Int) * (107505967705828588521 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1543815641791016800377227373925628330170227995116319342505883244588018251310274420830841455702250770161772926109498147121 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P07AtanP5 * (q11EdgeS003G003082P07AtanDown ^ 2)) = N3.frac (1543815641791016800377227373925628330170227995116319342505883244588018251310274420830841455702250770161772926109498147121) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1543815641791016800377227373925628330170227995116319342505883244588018251310274420830841455702250770161772926109498147121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1543815641791016800377227373925628330170227995116319342505883244588018251310274420830841455702250770161772926109498147121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P07AtanP5 * (q11EdgeS003G003082P07AtanDown ^ 2)) = q11EdgeS003G003082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P07AtanDown ^ 2) 5 q11EdgeS003G003082P07AtanP5 q11EdgeS003G003082P07AtanP6 q11EdgeS003G003082P07AtanP5_exact hBridge19
def q11EdgeS003G003082P07AtanSeries : QI := ⟨((-2352970948876438965994252826419640088776868090237580321989372654783682244130934879285048153302151379182590004242299759462327888448287306416199164701 : Rat) / (5005 * 2 ^ 481)), ((-2352970948848006110748318901700170896158883221047410911512758444471894685854865545841159208902247277256367045848571238272212063264482898653011385571 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G003082P07AtanShifted : QI := ⟨((505666211484402403955522864481293935452447289585222793245455768726951008542114012353518502094362363911096740469952764891874213665174756856736766661649944817125747 : Rat) / (477313995361328125 * 2 ^ 481)), ((505666211487113972340497471061722569818506063172509608880917685185838135533030231661950974953847590508027386086203721470389796736392767602124287223163783725495949 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G003082P07AtanPositive : QI := ⟨((4175477346223216760897648067368069817094782990473592323923552457451691935017191657643824336676924472314778090990012240376234490775842291163527117908252850908252531 : Rat) / (477313995361328125 * 2 ^ 481)), ((4175477346225928329297523216679146054608410365798011018755440511552522212156547361150755521649592650770898849717599692655257174705999129564317505899762071999657613 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G003082P07AtanValue : QI := ⟨((770271589545 : Rat) / 549755813888), ((385135794773 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c4643c3f7ca24d63 : q11EdgeS003G003082P07AtanSeries.lo = N3.frac (-2352970948876438965994252826419640088776868090237580321989372654783682244130934879285048153302151379182590004242299759462327888448287306416199164701) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87fb3c13c8b6400a : q11EdgeS003G003082P07AtanSeries.hi = N3.frac (-2352970948848006110748318901700170896158883221047410911512758444471894685854865545841159208902247277256367045848571238272212063264482898653011385571) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanSeries_exact : atser q11EdgeS003G003082P07AtanRatio = q11EdgeS003G003082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082P07AtanRatio q11EdgeS003G003082P07AtanDown q11EdgeS003G003082P07AtanUp q11EdgeS003G003082P07AtanH0 q11EdgeS003G003082P07AtanP6 q11EdgeS003G003082P07AtanSeries
    q11EdgeS003G003082P07AtanDown_exact q11EdgeS003G003082P07AtanUp_exact q11EdgeS003G003082P07AtanH0_exact q11EdgeS003G003082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P07AtanDown = N3.frac (-10368508461) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G003082P07AtanUp = N3.frac (-82948067687) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082P07AtanH0 = N3.frac (924138891116959149698443299197235073042976581990809118389656151385120663071853808594396302218859077671514611588293) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d71f1e0bcf85d0b2
  have hBridge7 : q11EdgeS003G003082P07AtanP6 = N3.frac (1543815641791016800377227373925628330170227995116319342505883244588018251310274420830841455702250770161772926109498147121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_fb9f4612973db1b6
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-10368508461 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10368508460 rfl
  have hBridge11 : q11EdgeS003G003082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-10368508461 : Int) * (924138891116959149698443299197235073042976581990809118389656151385120663071853808594396302218859077671514611588293 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (-9581941911685348684239674946255286362652055706996564568259100500517320464566446465366072576743353420603755428938344619047073 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanH0) = N3.frac (-9581941911685348684239674946255286362652055706996564568259100500517320464566446465366072576743353420603755428938344619047073) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G003082P07AtanDown) = N3.frac (10368508461) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-10368508461) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (10368508461 : Int) * (1543815641791016800377227373925628330170227995116319342505883244588018251310274420830841455702250770161772926109498147121 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (16007065544134302888504430018268688126111310537662623781950207363788999697933004668616454283198343807166108923127059350887911290781 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G003082P07AtanDown) * q11EdgeS003G003082P07AtanP6) = N3.frac (16007065544134302888504430018268688126111310537662623781950207363788999697933004668616454283198343807166108923127059350887911290781) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16007065544134302888504430018268688126111310537662623781950207363788999697933004668616454283198343807166108923127059350887911290781 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (16007065544134302888504430018268688126111310537662623781950207363788999697933004668616454283198343807166108923127059350887911290781 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G003082P07AtanDown) * q11EdgeS003G003082P07AtanP6) / (13 : Rat)) = N3.frac (16007065544134302888504430018268688126111310537662623781950207363788999697933004668616454283198343807166108923127059350887911290781) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-9581941911685348684239674946255286362652055706996564568259100500517320464566446465366072576743353420603755428938344619047073 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (16007065544134302888504430018268688126111310537662623781950207363788999697933004668616454283198343807166108923127059350887911290781 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-2352970948876438965994252826419640088776868090237580321989372654783682244130934879285048153302151379182590004242299759462327888448287306416199164701 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanH0) - (((-q11EdgeS003G003082P07AtanDown) * q11EdgeS003G003082P07AtanP6) / (13 : Rat))) = N3.frac (-2352970948876438965994252826419640088776868090237580321989372654783682244130934879285048153302151379182590004242299759462327888448287306416199164701) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-9581941911685348684239674946255286362652055706996564568259100500517320464566446465366072576743353420603755428938344619047073 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (16007065544134302888504430018268688126111310537662623781950207363788999697933004668616454283198343807166108923127059350887911290781 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-2352970948876426640553783843006415940365754023347723216280258654563370142471264761755280744888556544512791941517568241558457080612587122724505263331 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanH0) + (((-q11EdgeS003G003082P07AtanDown) * q11EdgeS003G003082P07AtanP6) / (13 : Rat))) = N3.frac (-2352970948876426640553783843006415940365754023347723216280258654563370142471264761755280744888556544512791941517568241558457080612587122724505263331) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-82948067687 : Int) * 137438953472 - (-10368508461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G003082P07AtanUp - q11EdgeS003G003082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-2352970948876426640553783843006415940365754023347723216280258654563370142471264761755280744888556544512791941517568241558457080612587122724505263331 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-2352970948848006110748318901700170896158883221047410911512758444471894685854865545841159208902247277256367045848571238272212063264482898653011385571 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanH0) + (((-q11EdgeS003G003082P07AtanDown) * q11EdgeS003G003082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P07AtanUp - q11EdgeS003G003082P07AtanDown)) = N3.frac (-2352970948848006110748318901700170896158883221047410911512758444471894685854865545841159208902247277256367045848571238272212063264482898653011385571) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G003082P07AtanSeries.lo = N3.frac (-2352970948876438965994252826419640088776868090237580321989372654783682244130934879285048153302151379182590004242299759462327888448287306416199164701) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c4643c3f7ca24d63
  have hBridge53 : q11EdgeS003G003082P07AtanSeries.hi = N3.frac (-2352970948848006110748318901700170896158883221047410911512758444471894685854865545841159208902247277256367045848571238272212063264482898653011385571) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_87fb3c13c8b6400a
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-2352970948876438965994252826419640088776868090237580321989372654783682244130934879285048153302151379182590004242299759462327888448287306416199164701 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-2352970948876438965994252826419640088776868090237580321989372654783682244130934879285048153302151379182590004242299759462327888448287306416199164701 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanH0) - (((-q11EdgeS003G003082P07AtanDown) * q11EdgeS003G003082P07AtanP6) / (13 : Rat))) = q11EdgeS003G003082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-2352970948848006110748318901700170896158883221047410911512758444471894685854865545841159208902247277256367045848571238272212063264482898653011385571 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-2352970948848006110748318901700170896158883221047410911512758444471894685854865545841159208902247277256367045848571238272212063264482898653011385571 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G003082P07AtanDown * q11EdgeS003G003082P07AtanH0) + (((-q11EdgeS003G003082P07AtanDown) * q11EdgeS003G003082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P07AtanUp - q11EdgeS003G003082P07AtanDown)) = q11EdgeS003G003082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fdda19952b42eff5 : q11EdgeS003G003082P07AtanShifted.lo = N3.frac (505666211484402403955522864481293935452447289585222793245455768726951008542114012353518502094362363911096740469952764891874213665174756856736766661649944817125747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2277f4a0f155a9d9 : q11EdgeS003G003082P07AtanShifted.hi = N3.frac (505666211487113972340497471061722569818506063172509608880917685185838135533030231661950974953847590508027386086203721470389796736392767602124287223163783725495949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanShifted_exact : atanS q11EdgeS003G003082P07AtanReduced = q11EdgeS003G003082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082P07AtanReduced q11EdgeS003G003082P07AtanRatio q11EdgeS003G003082P07AtanIndex q11EdgeS003G003082P07AtanSeries q11EdgeS003G003082P07AtanShifted
    q11EdgeS003G003082P07AtanIndex_exact q11EdgeS003G003082P07AtanRatio_exact q11EdgeS003G003082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G003082P07AtanSeries.lo = N3.frac (-2352970948876438965994252826419640088776868090237580321989372654783682244130934879285048153302151379182590004242299759462327888448287306416199164701) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c4643c3f7ca24d63
  have hBridge9 : q11EdgeS003G003082P07AtanSeries.hi = N3.frac (-2352970948848006110748318901700170896158883221047410911512758444471894685854865545841159208902247277256367045848571238272212063264482898653011385571) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_87fb3c13c8b6400a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-2352970948876438965994252826419640088776868090237580321989372654783682244130934879285048153302151379182590004242299759462327888448287306416199164701 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (505666211484402403955522864481293935452447289585222793245455768726951008542114012353518502094362363911096740469952764891874213665174756856736766661649944817125747 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G003082P07AtanSeries.lo) = N3.frac (505666211484402403955522864481293935452447289585222793245455768726951008542114012353518502094362363911096740469952764891874213665174756856736766661649944817125747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-2352970948848006110748318901700170896158883221047410911512758444471894685854865545841159208902247277256367045848571238272212063264482898653011385571 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (505666211487113972340497471061722569818506063172509608880917685185838135533030231661950974953847590508027386086203721470389796736392767602124287223163783725495949 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G003082P07AtanSeries.hi) = N3.frac (505666211487113972340497471061722569818506063172509608880917685185838135533030231661950974953847590508027386086203721470389796736392767602124287223163783725495949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G003082P07AtanShifted.lo = N3.frac (505666211484402403955522864481293935452447289585222793245455768726951008542114012353518502094362363911096740469952764891874213665174756856736766661649944817125747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fdda19952b42eff5
  have hBridge21 : q11EdgeS003G003082P07AtanShifted.hi = N3.frac (505666211487113972340497471061722569818506063172509608880917685185838135533030231661950974953847590508027386086203721470389796736392767602124287223163783725495949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2277f4a0f155a9d9
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (505666211484402403955522864481293935452447289585222793245455768726951008542114012353518502094362363911096740469952764891874213665174756856736766661649944817125747 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (505666211484402403955522864481293935452447289585222793245455768726951008542114012353518502094362363911096740469952764891874213665174756856736766661649944817125747 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G003082P07AtanSeries.lo) = q11EdgeS003G003082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (505666211487113972340497471061722569818506063172509608880917685185838135533030231661950974953847590508027386086203721470389796736392767602124287223163783725495949 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (505666211487113972340497471061722569818506063172509608880917685185838135533030231661950974953847590508027386086203721470389796736392767602124287223163783725495949 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G003082P07AtanSeries.hi) = q11EdgeS003G003082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G003082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5cfb1ba373a41775 : q11EdgeS003G003082P07AtanPositive.lo = N3.frac (4175477346223216760897648067368069817094782990473592323923552457451691935017191657643824336676924472314778090990012240376234490775842291163527117908252850908252531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19052b9a1c9ed282 : q11EdgeS003G003082P07AtanPositive.hi = N3.frac (4175477346225928329297523216679146054608410365798011018755440511552522212156547361150755521649592650770898849717599692655257174705999129564317505899762071999657613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G003082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P07AtanPositive_exact : atanP q11EdgeS003G003082P07AtanMagnitude = q11EdgeS003G003082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082P07AtanMagnitude q11EdgeS003G003082P07AtanReduced q11EdgeS003G003082P07AtanShifted q11EdgeS003G003082P07AtanPositive
    q11EdgeS003G003082P07AtanReduced_exact q11EdgeS003G003082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P07AtanMagnitude = N3.frac (49605057414628008043) (8498729939062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8498729939062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8498729939062499999 rfl
  have hInt7 : (1 : Int) * 8498729939062500000 < (49605057414628008043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41106327475565508042 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082P07AtanShifted.lo = N3.frac (505666211484402403955522864481293935452447289585222793245455768726951008542114012353518502094362363911096740469952764891874213665174756856736766661649944817125747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fdda19952b42eff5
  have hBridge24 : q11EdgeS003G003082P07AtanShifted.hi = N3.frac (505666211487113972340497471061722569818506063172509608880917685185838135533030231661950974953847590508027386086203721470389796736392767602124287223163783725495949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2277f4a0f155a9d9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (505666211487113972340497471061722569818506063172509608880917685185838135533030231661950974953847590508027386086203721470389796736392767602124287223163783725495949 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4175477346223216760897648067368069817094782990473592323923552457451691935017191657643824336676924472314778090990012240376234490775842291163527117908252850908252531 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P07AtanShifted.hi) = N3.frac (4175477346223216760897648067368069817094782990473592323923552457451691935017191657643824336676924472314778090990012240376234490775842291163527117908252850908252531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (505666211484402403955522864481293935452447289585222793245455768726951008542114012353518502094362363911096740469952764891874213665174756856736766661649944817125747 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4175477346225928329297523216679146054608410365798011018755440511552522212156547361150755521649592650770898849717599692655257174705999129564317505899762071999657613 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P07AtanShifted.lo) = N3.frac (4175477346225928329297523216679146054608410365798011018755440511552522212156547361150755521649592650770898849717599692655257174705999129564317505899762071999657613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082P07AtanPositive.lo = N3.frac (4175477346223216760897648067368069817094782990473592323923552457451691935017191657643824336676924472314778090990012240376234490775842291163527117908252850908252531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5cfb1ba373a41775
  have hBridge46 : q11EdgeS003G003082P07AtanPositive.hi = N3.frac (4175477346225928329297523216679146054608410365798011018755440511552522212156547361150755521649592650770898849717599692655257174705999129564317505899762071999657613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_19052b9a1c9ed282
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (4175477346223216760897648067368069817094782990473592323923552457451691935017191657643824336676924472314778090990012240376234490775842291163527117908252850908252531 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4175477346223216760897648067368069817094782990473592323923552457451691935017191657643824336676924472314778090990012240376234490775842291163527117908252850908252531 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P07AtanShifted.hi) = q11EdgeS003G003082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (4175477346225928329297523216679146054608410365798011018755440511552522212156547361150755521649592650770898849717599692655257174705999129564317505899762071999657613 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4175477346225928329297523216679146054608410365798011018755440511552522212156547361150755521649592650770898849717599692655257174705999129564317505899762071999657613 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P07AtanShifted.lo) = q11EdgeS003G003082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082P07AtanValue_exact : atanI q11EdgeS003G003082P07AtanArgument = q11EdgeS003G003082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082P07AtanArgument q11EdgeS003G003082P07AtanMagnitude q11EdgeS003G003082P07AtanPositive q11EdgeS003G003082P07AtanValue
    q11EdgeS003G003082P07AtanMagnitude_exact q11EdgeS003G003082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P07AtanArgument = N3.frac (49605057414628008043) (8498729939062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8498729939062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8498729939062499999 rfl
  have hInt7 : (0 : Int) * 8498729939062500000 ≤ (49605057414628008043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49605057414628008043 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P07AtanPositive.lo = N3.frac (4175477346223216760897648067368069817094782990473592323923552457451691935017191657643824336676924472314778090990012240376234490775842291163527117908252850908252531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5cfb1ba373a41775
  have hBridge10 : q11EdgeS003G003082P07AtanPositive.hi = N3.frac (4175477346225928329297523216679146054608410365798011018755440511552522212156547361150755521649592650770898849717599692655257174705999129564317505899762071999657613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_19052b9a1c9ed282
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1540543179090 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (4175477346223216760897648067368069817094782990473592323923552457451691935017191657643824336676924472314778090990012240376234490775842291163527117908252850908252531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 52161128654388684398617551468107275293266274170151550229467533332302850696432206445444132366369014871957755849294557039996240251382501489132326325380391481901056 rfl
  have hInt13 : (4175477346223216760897648067368069817094782990473592323923552457451691935017191657643824336676924472314778090990012240376234490775842291163527117908252850908252531 : Int) * 1099511627776 < ((1540543179090 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2927947417475131945115102795958268563991961254218478479458429306367439571940158165392578489900930125229462415938470974040577245747693935117843673674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS003G003082P07AtanPositive.lo) = N3.frac (1540543179090) 1099511627776 := root129_rdn_cert (1540543179090 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1540543179092 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (4175477346225928329297523216679146054608410365798011018755440511552522212156547361150755521649592650770898849717599692655257174705999129564317505899762071999657613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53453567697557149077376099083761861274133981356154556354620744230750782835380722322360474305259893764375796762481172434525239283130250401063275450053384300658687 rfl
  have hInt17 : (4175477346225928329297523216679146054608410365798011018755440511552522212156547361150755521649592650770898849717599692655257174705999129564317505899762071999657613 : Int) * 1099511627776 ≤ (1540543179092 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2926654978431963480436344248342613978011093547032475473333276095468991639801209649515662147962039246337044375025284358646048246715946186205912724549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS003G003082P07AtanPositive.hi) = N3.frac (1540543179092) 1099511627776 := root129_rup_cert (1540543179092 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082P07AtanValue.lo = N3.frac (770271589545) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G003082P07AtanValue.hi = N3.frac (385135794773) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1540543179090 : Int) * 549755813888 = (770271589545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082P07AtanPositive.lo) = q11EdgeS003G003082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1540543179092 : Int) * 274877906944 = (385135794773 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082P07AtanPositive.hi) = q11EdgeS003G003082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082P07 : EV := ⟨⟨((-713388332205 : Rat) / 1099511627776), ((-713388332201 : Rat) / 1099511627776)⟩, ⟨((268730816327 : Rat) / 1099511627776), ((537461632657 : Rat) / 2199023255552)⟩, ⟨((770271589545 : Rat) / 549755813888), ((385135794773 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G003082P07AtU_exact : edge q11EdgeS003G003082P07U q11EdgeS003G003082Y = q11EdgeS003G003082P07 := by
  refine q11Edge082_exact q11EdgeS003G003082P07U q11EdgeS003G003082Y q11EdgeS003G003082P07LogArgument q11EdgeS003G003082P07AtanArgument q11EdgeS003G003082P07LogValue q11EdgeS003G003082P07AtanValue q11EdgeS003G003082P07
    q11EdgeS003G003082P07LogArgument_exact q11EdgeS003G003082P07AtanArgument_exact q11EdgeS003G003082P07LogValue_exact q11EdgeS003G003082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P07U = N3.frac (49605057414628008043) (39415095738215175625) := rfl
  have hBridge5 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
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
  have hInt17 : 0 < (39415095738215175625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39415095738215175624 rfl
  have hInt18 : (0 : Int) * 39415095738215175625 ≤ (49605057414628008043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49605057414628008043 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082P07LogValue.lo = N3.frac (268730816327) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G003082P07LogValue.hi = N3.frac (537461632657) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (268730816327 : Int) * (1099511627776 : Int) = (268730816327 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.lo) = N3.frac (268730816327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (537461632657 : Int) * (2199023255552 : Int) = (537461632657 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.hi) = N3.frac (537461632657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082P07AtanValue.lo = N3.frac (770271589545) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G003082P07AtanValue.hi = N3.frac (385135794773) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((268730816327 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-830780811449 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.lo) - (1 : Rat)) = N3.frac (-830780811449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39415095738215175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43337356074071848120389468160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49605057414628008043 : Int) * (-830780811449 : Int) * (43337356074071848120389468160000 : Int) = (-41210929850898890564446038484307 : Int) * 39415095738215175625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.lo) - (1 : Rat))) = N3.frac (-41210929850898890564446038484307) (43337356074071848120389468160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (770271589545 : Int) * (1083433901851796203009736704 : Int) = (327316510963767643105078125 : Int) * 63064153181144281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082P07AtanValue.lo) = N3.frac (327316510963767643105078125) (1083433901851796203009736704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43337356074071848120389468160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43337356074071848120389468160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-41210929850898890564446038484307 : Int) * 1083433901851796203009736704 + (327316510963767643105078125 : Int) * 43337356074071848120389468160000) * (43337356074071848120389468160000 : Int) = (-28118269412348184840242913484307 : Int) * 43337356074071848120389468160000 * 1083433901851796203009736704 := rfl
  have hBridge57 : ((q11EdgeS003G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P07AtanValue.lo)) = N3.frac (-28118269412348184840242913484307) (43337356074071848120389468160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((537461632657 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1661561622895 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1661561622895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39415095738215175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17334942429628739248155787264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49605057414628008043 : Int) * (-1661561622895 : Int) * (17334942429628739248155787264000 : Int) = (-16484371940329793191329638588897 : Int) * 39415095738215175625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.hi) - (1 : Rat))) = N3.frac (-16484371940329793191329638588897) (17334942429628739248155787264000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (541716950925898101504868352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (385135794773 : Int) * (541716950925898101504868352 : Int) = (163658255482096289801015625 : Int) * 63064153181144281 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082P07AtanValue.hi) = N3.frac (163658255482096289801015625) (541716950925898101504868352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17334942429628739248155787264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (541716950925898101504868352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17334942429628739248155787264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-16484371940329793191329638588897 : Int) * 541716950925898101504868352 + (163658255482096289801015625 : Int) * 17334942429628739248155787264000) * (17334942429628739248155787264000 : Int) = (-11247307764902711917697138588897 : Int) * 17334942429628739248155787264000 * 541716950925898101504868352 := rfl
  have hBridge77 : ((q11EdgeS003G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P07AtanValue.hi)) = N3.frac (-11247307764902711917697138588897) (17334942429628739248155787264000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43337356074071848120389468160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-713388332205 : Int) * 43337356074071848120389468160000 ≤ (-28118269412348184840242913484307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41278505772294429330220691488768 rfl
  have hInt80 : (-28118269412348184840242913484307 : Int) * 1099511627776 < ((-713388332205 : Int)+1) * 43337356074071848120389468160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2058850301777418790168776671231 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P07AtanValue.lo))) = N3.frac (-713388332205) 1099511627776 := root129_rdn_cert (-713388332205 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17334942429628739248155787264000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-713388332201 : Int)-1) * 17334942429628739248155787264000 < (-11247307764902711917697138588897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4706939385821089283668524924927 rfl
  have hInt84 : (-11247307764902711917697138588897 : Int) * 1099511627776 ≤ (-713388332201 : Int) * 17334942429628739248155787264000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12628003043807649964487262339072 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P07AtanValue.hi))) = N3.frac (-713388332201) 1099511627776 := root129_rup_cert (-713388332201 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082P07.g.lo = N3.frac (-713388332205) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-713388332205 : Int) * 1099511627776 = (-713388332205 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P07AtanValue.lo))) = q11EdgeS003G003082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082P07.g.hi = N3.frac (-713388332201) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-713388332201 : Int) * 1099511627776 = (-713388332201 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P07AtanValue.hi))) = q11EdgeS003G003082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082P07.l.lo = N3.frac (268730816327) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (268730816327 : Int) * 1099511627776 = (268730816327 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.lo) = q11EdgeS003G003082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082P07.l.hi = N3.frac (537461632657) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (537461632657 : Int) * 2199023255552 = (537461632657 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P07LogValue.hi) = q11EdgeS003G003082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082P07.a.lo = N3.frac (770271589545) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (770271589545 : Int) * 549755813888 = (770271589545 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G003082P07AtanValue.lo = q11EdgeS003G003082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082P07.a.hi = N3.frac (385135794773) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (385135794773 : Int) * 274877906944 = (385135794773 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G003082P07AtanValue.hi = q11EdgeS003G003082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082P07_exact : edge (q11EdgeS003G003082X - pinnedEdge 7) q11EdgeS003G003082Y = q11EdgeS003G003082P07 := by
  rw [q11EdgeS003G003082P07U_exact]
  exact q11EdgeS003G003082P07AtU_exact

end Li2Lean.P0.Q11Data
end
