/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G021.Coordinates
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
def q11EdgeS000G021082P07U : Rat := ((50041139542504047227 : Rat) / 39073124182478005625)
def q11EdgeS000G021082P07LogArgument : Rat := ((2506291985592553934463950769925046389529 : Rat) / 1526709033379347515414867536877531640625)
def q11EdgeS000G021082P07AtanArgument : Rat := ((50041139542504047227 : Rat) / 1475241973437500000)
theorem q11EdgeS000G021082P07U_exact : q11EdgeS000G021082X - pinnedEdge 7 = q11EdgeS000G021082P07U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39073124182478005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 32 - (36 : Int) * 312584993459824045000) * (39073124182478005625 : Int) = (50041139542504047227 : Int) * 312584993459824045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G021082X - pinnedEdge 7) = N3.frac (50041139542504047227) (39073124182478005625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082P07U = N3.frac (50041139542504047227) (39073124182478005625) := rfl
  have hInt9 : (39073124182478005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39073124182478005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (50041139542504047227 : Int) * 39073124182478005625 = (50041139542504047227 : Int) * 39073124182478005625 := rfl
  have hBridge12 : (q11EdgeS000G021082X - pinnedEdge 7) = q11EdgeS000G021082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082P07LogArgument_exact : q11EdgeS000G021082P07U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082P07LogArgument := by
  have hBridge1 : q11EdgeS000G021082P07U = N3.frac (50041139542504047227) (39073124182478005625) := rfl
  have hInt2 : (39073124182478005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39073124182478005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1526709033379347515414867536877531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50041139542504047227 : Int) * (50041139542504047227 : Int) * (1526709033379347515414867536877531640625 : Int) = (2504115646712362165008384363675046389529 : Int) * 39073124182478005625 * 39073124182478005625 := rfl
  have hBridge6 : (q11EdgeS000G021082P07U * q11EdgeS000G021082P07U) = N3.frac (2504115646712362165008384363675046389529) (1526709033379347515414867536877531640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07U ^ 2) = (q11EdgeS000G021082P07U * q11EdgeS000G021082P07U) := pow_two q11EdgeS000G021082P07U
  have hBridge8 : (q11EdgeS000G021082P07U ^ 2) = N3.frac (2504115646712362165008384363675046389529) (1526709033379347515414867536877531640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt10 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3908375125451129639462060894406481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2360387157500000 : Int) * (2360387157500000 : Int) * (3908375125451129639462060894406481 : Int) = (5571427533290929806250000000000 : Int) * 62516998691964809 * 62516998691964809 := rfl
  have hBridge14 : (q11EdgeS000G021082Y * q11EdgeS000G021082Y) = N3.frac (5571427533290929806250000000000) (3908375125451129639462060894406481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G021082Y ^ 2) = (q11EdgeS000G021082Y * q11EdgeS000G021082Y) := pow_two q11EdgeS000G021082Y
  have hBridge16 : (q11EdgeS000G021082Y ^ 2) = N3.frac (5571427533290929806250000000000) (3908375125451129639462060894406481) := hBridge15.trans hBridge14
  have hInt17 : (1526709033379347515414867536877531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3908375125451129639462060894406481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1526709033379347515414867536877531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2504115646712362165008384363675046389529 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 1526709033379347515414867536877531640625) * (1526709033379347515414867536877531640625 : Int) = (2506291985592553934463950769925046389529 : Int) * 1526709033379347515414867536877531640625 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082P07U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (2506291985592553934463950769925046389529) (1526709033379347515414867536877531640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082P07LogArgument = N3.frac (2506291985592553934463950769925046389529) (1526709033379347515414867536877531640625) := rfl
  have hInt23 : (1526709033379347515414867536877531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1526709033379347515414867536877531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2506291985592553934463950769925046389529 : Int) * 1526709033379347515414867536877531640625 = (2506291985592553934463950769925046389529 : Int) * 1526709033379347515414867536877531640625 := rfl
  have hBridge26 : ((q11EdgeS000G021082P07U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082P07AtanArgument_exact : q11EdgeS000G021082P07U / q11EdgeS000G021082Y = q11EdgeS000G021082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G021082P07U = N3.frac (50041139542504047227) (39073124182478005625) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (39073124182478005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1475241973437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50041139542504047227 : Int) * 62516998691964809 * (1475241973437500000 : Int) = (50041139542504047227 : Int) * 39073124182478005625 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082P07U / q11EdgeS000G021082Y) = N3.frac (50041139542504047227) (1475241973437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082P07AtanArgument = N3.frac (50041139542504047227) (1475241973437500000) := rfl
  have hInt10 : (1475241973437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1475241973437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50041139542504047227 : Int) * 1475241973437500000 = (50041139542504047227 : Int) * 1475241973437500000 := rfl
  have hBridge13 : (q11EdgeS000G021082P07U / q11EdgeS000G021082Y) = q11EdgeS000G021082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082P07LogK : Int := 1
def q11EdgeS000G021082P07LogDown : Rat := ((56405991591 : Rat) / 68719476736)
def q11EdgeS000G021082P07LogUp : Rat := ((902495865457 : Rat) / 1099511627776)
def q11EdgeS000G021082P07LogY : Rat := ((-12313485145 : Rat) / 125125468327)
theorem q11EdgeS000G021082P07LogK_exact : logRed q11EdgeS000G021082P07LogArgument = q11EdgeS000G021082P07LogK := by
  have hBridge1 : q11EdgeS000G021082P07LogArgument = N3.frac (2506291985592553934463950769925046389529) (1526709033379347515414867536877531640625) := rfl
  have hInt2 : (1526709033379347515414867536877531640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-312867999942829851356666152654334766181 : Int) * 2506291985592553934463950769925046389529 + (513613624902321532617816964924731569982 : Int) * 1526709033379347515414867536877531640625 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082P07LogArgument.num = (2506291985592553934463950769925046389529 : Int) ∧ q11EdgeS000G021082P07LogArgument.den = (1526709033379347515414867536877531640625 : Nat) := N3.canonical hInt2 (-312867999942829851356666152654334766181) (513613624902321532617816964924731569982) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2506291985592553934463950769925046389529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2506291985592553934463950769925046389529 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2506291985592553934463950769925046389529 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1526709033379347515414867536877531640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1526709033379347515414867536877531640625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1526709033379347515414867536877531640625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1526709033379347515414867536877531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1526709033379347515414867536877531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2506291985592553934463950769925046389529 : Int) * 1 * (1526709033379347515414867536877531640625 : Int) = (2506291985592553934463950769925046389529 : Int) * 1526709033379347515414867536877531640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082P07LogArgument / pow2z (0 : Int)) = N3.frac (2506291985592553934463950769925046389529) (1526709033379347515414867536877531640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1526709033379347515414867536877531640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1526709033379347515414867536877531640624 rfl
  have hInt41 : (4 : Int) * 1526709033379347515414867536877531640625 < (2506291985592553934463950769925046389529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1412039823260271741732382162265012606086 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G021082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G021082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2506291985592553934463950769925046389529 : Int) - (Nat.log2 1526709033379347515414867536877531640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G021082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G021082P07LogDown_exact : rdn (q11EdgeS000G021082P07LogArgument / pow2z q11EdgeS000G021082P07LogK) = q11EdgeS000G021082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G021082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P07LogArgument = N3.frac (2506291985592553934463950769925046389529) (1526709033379347515414867536877531640625) := rfl
  have hInt10 : (1526709033379347515414867536877531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3053418066758695030829735073755063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2506291985592553934463950769925046389529 : Int) * 1 * (3053418066758695030829735073755063281250 : Int) = (2506291985592553934463950769925046389529 : Int) * 1526709033379347515414867536877531640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P07LogArgument / pow2z q11EdgeS000G021082P07LogK) = N3.frac (2506291985592553934463950769925046389529) (3053418066758695030829735073755063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3053418066758695030829735073755063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902495865456 : Int) * 3053418066758695030829735073755063281250 ≤ (2506291985592553934463950769925046389529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2437259825683379864442393489576664457504 rfl
  have hInt18 : (2506291985592553934463950769925046389529 : Int) * 1099511627776 < ((902495865456 : Int)+1) * 3053418066758695030829735073755063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616158241075315166387341584178398823745 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082P07LogArgument / pow2z q11EdgeS000G021082P07LogK)) = N3.frac (902495865456) 1099511627776 := root129_rdn_cert (902495865456 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P07LogDown = N3.frac (56405991591) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902495865456 : Int) * 68719476736 = (56405991591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082P07LogArgument / pow2z q11EdgeS000G021082P07LogK)) = q11EdgeS000G021082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P07LogUp_exact : rup (q11EdgeS000G021082P07LogArgument / pow2z q11EdgeS000G021082P07LogK) = q11EdgeS000G021082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G021082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P07LogArgument = N3.frac (2506291985592553934463950769925046389529) (1526709033379347515414867536877531640625) := rfl
  have hInt10 : (1526709033379347515414867536877531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3053418066758695030829735073755063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2506291985592553934463950769925046389529 : Int) * 1 * (3053418066758695030829735073755063281250 : Int) = (2506291985592553934463950769925046389529 : Int) * 1526709033379347515414867536877531640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P07LogArgument / pow2z q11EdgeS000G021082P07LogK) = N3.frac (2506291985592553934463950769925046389529) (3053418066758695030829735073755063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3053418066758695030829735073755063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902495865457 : Int)-1) * 3053418066758695030829735073755063281250 < (2506291985592553934463950769925046389529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2437259825683379864442393489576664457503 rfl
  have hInt18 : (2506291985592553934463950769925046389529 : Int) * 1099511627776 ≤ (902495865457 : Int) * 3053418066758695030829735073755063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616158241075315166387341584178398823746 rfl
  have hBridge19 : (rup (q11EdgeS000G021082P07LogArgument / pow2z q11EdgeS000G021082P07LogK)) = N3.frac (902495865457) 1099511627776 := root129_rup_cert (902495865457 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P07LogUp = N3.frac (902495865457) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902495865457 : Int) * 1099511627776 = (902495865457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082P07LogArgument / pow2z q11EdgeS000G021082P07LogK)) = q11EdgeS000G021082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P07LogY_exact : logCoordinate q11EdgeS000G021082P07LogDown = q11EdgeS000G021082P07LogY := by
  have hBridge1 : q11EdgeS000G021082P07LogDown = N3.frac (56405991591) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((56405991591 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-12313485145 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082P07LogDown - (1 : Rat)) = N3.frac (-12313485145) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((56405991591 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (125125468327 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082P07LogDown + (1 : Rat)) = N3.frac (125125468327) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12313485145 : Int) * 68719476736 * (125125468327 : Int) = (-12313485145 : Int) * 68719476736 * (125125468327 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082P07LogDown - (1 : Rat)) / (q11EdgeS000G021082P07LogDown + (1 : Rat))) = N3.frac (-12313485145) (125125468327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082P07LogDown = ((q11EdgeS000G021082P07LogDown - (1 : Rat)) / (q11EdgeS000G021082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082P07LogDown = N3.frac (-12313485145) (125125468327) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt23 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12313485145 : Int) * 125125468327 = (-12313485145 : Int) * 125125468327 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082P07LogDown = q11EdgeS000G021082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082P07LogH0 : Rat := ((654030898968093592398295338462021987281067837971245593060192767482686278466478599641831393368011281521425399097532 : Rat) / 651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757)
def q11EdgeS000G021082P07LogH1 : Rat := ((13960835425644377926230377169505485864361653018422564051428084208329216589192270701711838471 : Rat) / 41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933)
def q11EdgeS000G021082P07LogH2 : Rat := ((2678082947080732626446831402216901560248190714217883107165270858163552 : Rat) / 13297730741392425665471628567014924503832780623395488150025554328743385)
def q11EdgeS000G021082P07LogH3 : Rat := ((24451344819270202908334666637081533978473887759 : Rat) / 169869769931336481917108555614260293128321819413)
def q11EdgeS000G021082P07LogH4 : Rat := ((173584808312307103007444 : Rat) / 1549981899581056937713971)
def q11EdgeS000G021082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P07LogP1 : Rat := ((151621916416135671025 : Rat) / 15656382824051080178929)
def q11EdgeS000G021082P07LogP2 : Rat := ((22989205537701631686681264499427024550625 : Rat) / 245122323133241676648064293815671418655587041)
def q11EdgeS000G021082P07LogP3 : Rat := ((3485667400510760105424039442880416922309377086893483458140625 : Rat) / 3837728929694783741838853843294350506156646644558582438679813659089)
def q11EdgeS000G021082P07LogP4 : Rat := ((528503571254691368482267436992533768368480353478266376541766831490586483187890625 : Rat) / 60084953298237347618530090702891145638626383529973546381441347662871973139582644327135681)
def q11EdgeS000G021082P07LogP5 : Rat := ((80132724306408017541123294623861143361124132817721503723847712371755317906073071713125246388681640625 : Rat) / 940713030802434508895486388624571908787346901148745154385256895296202007297089463529857276490556201395540265649)
def q11EdgeS000G021082P07LogP6 : Rat := ((12149877226983439697655150810017638614923552800666528057434687005717849666839500643105367825448311771408429986582275390625 : Rat) / 14728163337816270372390398549150722303982539854981724251392435912472844150691835158987096168276188839352791681253415569047975112309921)
theorem q11EdgeS000G021082P07LogH6_exact : hsum (q11EdgeS000G021082P07LogY ^ 2) 6 0 = q11EdgeS000G021082P07LogH6 := by
  have hBridge1 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt2 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge6 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge8 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082P07LogH5_exact : hsum (q11EdgeS000G021082P07LogY ^ 2) 5 1 = q11EdgeS000G021082P07LogH5 := by
  have hBridge1 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt2 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge6 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge8 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151621916416135671025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15656382824051080178929 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH6)) = q11EdgeS000G021082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P07LogY ^ 2) 5 0 q11EdgeS000G021082P07LogH6 q11EdgeS000G021082P07LogH5 q11EdgeS000G021082P07LogH6_exact hBridge32
theorem q11EdgeS000G021082P07LogH4_exact : hsum (q11EdgeS000G021082P07LogY ^ 2) 4 2 = q11EdgeS000G021082P07LogH4 := by
  have hBridge1 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt2 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge6 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge8 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P07LogH4 = N3.frac (173584808312307103007444) (1549981899581056937713971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172220211064561881968219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151621916416135671025 : Int) * (1 : Int) * (172220211064561881968219 : Int) = (151621916416135671025 : Int) * 15656382824051080178929 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH5) = N3.frac (151621916416135671025) (172220211064561881968219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172220211064561881968219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1549981899581056937713971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172220211064561881968219 + (151621916416135671025 : Int) * 9) * (1549981899581056937713971 : Int) = (173584808312307103007444 : Int) * 9 * 172220211064561881968219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH5)) = N3.frac (173584808312307103007444) (1549981899581056937713971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1549981899581056937713971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1549981899581056937713971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173584808312307103007444 : Int) * 1549981899581056937713971 = (173584808312307103007444 : Int) * 1549981899581056937713971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH5)) = q11EdgeS000G021082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P07LogY ^ 2) 4 1 q11EdgeS000G021082P07LogH5 q11EdgeS000G021082P07LogH4 q11EdgeS000G021082P07LogH5_exact hBridge32
theorem q11EdgeS000G021082P07LogH3_exact : hsum (q11EdgeS000G021082P07LogY ^ 2) 3 3 = q11EdgeS000G021082P07LogH3 := by
  have hBridge1 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt2 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge6 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge8 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P07LogH3 = N3.frac (24451344819270202908334666637081533978473887759) (169869769931336481917108555614260293128321819413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P07LogH4 = N3.frac (173584808312307103007444) (1549981899581056937713971) := rfl
  have hInt19 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1549981899581056937713971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24267109990190925988158365087751470446903117059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151621916416135671025 : Int) * (173584808312307103007444 : Int) * (24267109990190925988158365087751470446903117059 : Int) = (26319261297039560025185935618580504510110100 : Int) * 15656382824051080178929 * 1549981899581056937713971 := rfl
  have hBridge23 : ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH4) = N3.frac (26319261297039560025185935618580504510110100) (24267109990190925988158365087751470446903117059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24267109990190925988158365087751470446903117059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (169869769931336481917108555614260293128321819413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24267109990190925988158365087751470446903117059 + (26319261297039560025185935618580504510110100 : Int) * 7) * (169869769931336481917108555614260293128321819413 : Int) = (24451344819270202908334666637081533978473887759 : Int) * 7 * 24267109990190925988158365087751470446903117059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH4)) = N3.frac (24451344819270202908334666637081533978473887759) (169869769931336481917108555614260293128321819413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169869769931336481917108555614260293128321819413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169869769931336481917108555614260293128321819413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24451344819270202908334666637081533978473887759 : Int) * 169869769931336481917108555614260293128321819413 = (24451344819270202908334666637081533978473887759 : Int) * 169869769931336481917108555614260293128321819413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH4)) = q11EdgeS000G021082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P07LogY ^ 2) 3 2 q11EdgeS000G021082P07LogH4 q11EdgeS000G021082P07LogH3 q11EdgeS000G021082P07LogH4_exact hBridge32
theorem q11EdgeS000G021082P07LogH2_exact : hsum (q11EdgeS000G021082P07LogY ^ 2) 2 4 = q11EdgeS000G021082P07LogH2 := by
  have hBridge1 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt2 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge6 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge8 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P07LogH2 = N3.frac (2678082947080732626446831402216901560248190714217883107165270858163552) (13297730741392425665471628567014924503832780623395488150025554328743385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P07LogH3 = N3.frac (24451344819270202908334666637081533978473887759) (169869769931336481917108555614260293128321819413) := rfl
  have hInt19 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169869769931336481917108555614260293128321819413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2659546148278485133094325713402984900766556124679097630005110865748677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151621916416135671025 : Int) * (24451344819270202908334666637081533978473887759 : Int) * (2659546148278485133094325713402984900766556124679097630005110865748677 : Int) = (3707359760449498670501137762783331896326917907757095432031998482975 : Int) * 15656382824051080178929 * 169869769931336481917108555614260293128321819413 := rfl
  have hBridge23 : ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH3) = N3.frac (3707359760449498670501137762783331896326917907757095432031998482975) (2659546148278485133094325713402984900766556124679097630005110865748677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2659546148278485133094325713402984900766556124679097630005110865748677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13297730741392425665471628567014924503832780623395488150025554328743385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2659546148278485133094325713402984900766556124679097630005110865748677 + (3707359760449498670501137762783331896326917907757095432031998482975 : Int) * 5) * (13297730741392425665471628567014924503832780623395488150025554328743385 : Int) = (2678082947080732626446831402216901560248190714217883107165270858163552 : Int) * 5 * 2659546148278485133094325713402984900766556124679097630005110865748677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH3)) = N3.frac (2678082947080732626446831402216901560248190714217883107165270858163552) (13297730741392425665471628567014924503832780623395488150025554328743385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13297730741392425665471628567014924503832780623395488150025554328743385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13297730741392425665471628567014924503832780623395488150025554328743385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2678082947080732626446831402216901560248190714217883107165270858163552 : Int) * 13297730741392425665471628567014924503832780623395488150025554328743385 = (2678082947080732626446831402216901560248190714217883107165270858163552 : Int) * 13297730741392425665471628567014924503832780623395488150025554328743385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH3)) = q11EdgeS000G021082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P07LogY ^ 2) 2 3 q11EdgeS000G021082P07LogH3 q11EdgeS000G021082P07LogH2 q11EdgeS000G021082P07LogH3_exact hBridge32
theorem q11EdgeS000G021082P07LogH1_exact : hsum (q11EdgeS000G021082P07LogY ^ 2) 1 5 = q11EdgeS000G021082P07LogH1 := by
  have hBridge1 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt2 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge6 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge8 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P07LogH1 = N3.frac (13960835425644377926230377169505485864361653018422564051428084208329216589192270701711838471) (41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P07LogH2 = N3.frac (2678082947080732626446831402216901560248190714217883107165270858163552) (13297730741392425665471628567014924503832780623395488150025554328743385) := rfl
  have hInt19 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13297730741392425665471628567014924503832780623395488150025554328743385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151621916416135671025 : Int) * (2678082947080732626446831402216901560248190714217883107165270858163552 : Int) * (41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 : Int) = (81211213751550626349926217137631221838958422998674837315132898205790793948679862143496160 : Int) * 15656382824051080178929 * 13297730741392425665471628567014924503832780623395488150025554328743385 := rfl
  have hBridge23 : ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH2) = N3.frac (81211213751550626349926217137631221838958422998674837315132898205790793948679862143496160) (41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 + (81211213751550626349926217137631221838958422998674837315132898205790793948679862143496160 : Int) * 3) * (41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 : Int) = (13960835425644377926230377169505485864361653018422564051428084208329216589192270701711838471 : Int) * 3 * 41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH2)) = N3.frac (13960835425644377926230377169505485864361653018422564051428084208329216589192270701711838471) (41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13960835425644377926230377169505485864361653018422564051428084208329216589192270701711838471 : Int) * 41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 = (13960835425644377926230377169505485864361653018422564051428084208329216589192270701711838471 : Int) * 41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH2)) = q11EdgeS000G021082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P07LogY ^ 2) 1 4 q11EdgeS000G021082P07LogH2 q11EdgeS000G021082P07LogH1 q11EdgeS000G021082P07LogH2_exact hBridge32
theorem q11EdgeS000G021082P07LogH0_exact : hsum (q11EdgeS000G021082P07LogY ^ 2) 0 6 = q11EdgeS000G021082P07LogH0 := by
  have hBridge1 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt2 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge6 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge8 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P07LogH0 = N3.frac (654030898968093592398295338462021987281067837971245593060192767482686278466478599641831393368011281521425399097532) (651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P07LogH1 = N3.frac (13960835425644377926230377169505485864361653018422564051428084208329216589192270701711838471) (41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933) := rfl
  have hInt19 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151621916416135671025 : Int) * (13960835425644377926230377169505485864361653018422564051428084208329216589192270701711838471 : Int) * (651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 : Int) = (2116768622006477733723271145193654491436435475165201071209739042418287409595601415640300760055833954315995002775 : Int) * 15656382824051080178929 * 41638872635678481899641352857103563927568083786271667642338853930370277385730772518705026933 := rfl
  have hBridge23 : ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH1) = N3.frac (2116768622006477733723271145193654491436435475165201071209739042418287409595601415640300760055833954315995002775) (651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 + (2116768622006477733723271145193654491436435475165201071209739042418287409595601415640300760055833954315995002775 : Int) * 1) * (651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 : Int) = (654030898968093592398295338462021987281067837971245593060192767482686278466478599641831393368011281521425399097532 : Int) * 1 * 651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH1)) = N3.frac (654030898968093592398295338462021987281067837971245593060192767482686278466478599641831393368011281521425399097532) (651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (654030898968093592398295338462021987281067837971245593060192767482686278466478599641831393368011281521425399097532 : Int) * 651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 = (654030898968093592398295338462021987281067837971245593060192767482686278466478599641831393368011281521425399097532 : Int) * 651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P07LogY ^ 2) * q11EdgeS000G021082P07LogH1)) = q11EdgeS000G021082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P07LogY ^ 2) 0 5 q11EdgeS000G021082P07LogH1 q11EdgeS000G021082P07LogH0 q11EdgeS000G021082P07LogH1_exact hBridge32
theorem q11EdgeS000G021082P07LogP0_exact : (q11EdgeS000G021082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P07LogP0 := by
  have hBridge1 : q11EdgeS000G021082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082P07LogP1_exact : (q11EdgeS000G021082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P07LogP1 := by
  have hBridge1 : q11EdgeS000G021082P07LogP1 = N3.frac (151621916416135671025) (15656382824051080178929) := rfl
  have hBridge2 : q11EdgeS000G021082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt4 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge8 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge10 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (151621916416135671025 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 1 * 15656382824051080178929 := rfl
  have hBridge15 : (q11EdgeS000G021082P07LogP0 * (q11EdgeS000G021082P07LogY ^ 2)) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151621916416135671025 : Int) * 15656382824051080178929 = (151621916416135671025 : Int) * 15656382824051080178929 := rfl
  have hBridge19 : (q11EdgeS000G021082P07LogP0 * (q11EdgeS000G021082P07LogY ^ 2)) = q11EdgeS000G021082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P07LogY ^ 2) 0 q11EdgeS000G021082P07LogP0 q11EdgeS000G021082P07LogP1 q11EdgeS000G021082P07LogP0_exact hBridge19
theorem q11EdgeS000G021082P07LogP2_exact : (q11EdgeS000G021082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P07LogP2 := by
  have hBridge1 : q11EdgeS000G021082P07LogP2 = N3.frac (22989205537701631686681264499427024550625) (245122323133241676648064293815671418655587041) := rfl
  have hBridge2 : q11EdgeS000G021082P07LogP1 = N3.frac (151621916416135671025) (15656382824051080178929) := rfl
  have hBridge3 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt4 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge8 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge10 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge9.trans hBridge8
  have hInt11 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (245122323133241676648064293815671418655587041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151621916416135671025 : Int) * (151621916416135671025 : Int) * (245122323133241676648064293815671418655587041 : Int) = (22989205537701631686681264499427024550625 : Int) * 15656382824051080178929 * 15656382824051080178929 := rfl
  have hBridge15 : (q11EdgeS000G021082P07LogP1 * (q11EdgeS000G021082P07LogY ^ 2)) = N3.frac (22989205537701631686681264499427024550625) (245122323133241676648064293815671418655587041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245122323133241676648064293815671418655587041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245122323133241676648064293815671418655587041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22989205537701631686681264499427024550625 : Int) * 245122323133241676648064293815671418655587041 = (22989205537701631686681264499427024550625 : Int) * 245122323133241676648064293815671418655587041 := rfl
  have hBridge19 : (q11EdgeS000G021082P07LogP1 * (q11EdgeS000G021082P07LogY ^ 2)) = q11EdgeS000G021082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P07LogY ^ 2) 1 q11EdgeS000G021082P07LogP1 q11EdgeS000G021082P07LogP2 q11EdgeS000G021082P07LogP1_exact hBridge19
theorem q11EdgeS000G021082P07LogP3_exact : (q11EdgeS000G021082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P07LogP3 := by
  have hBridge1 : q11EdgeS000G021082P07LogP3 = N3.frac (3485667400510760105424039442880416922309377086893483458140625) (3837728929694783741838853843294350506156646644558582438679813659089) := rfl
  have hBridge2 : q11EdgeS000G021082P07LogP2 = N3.frac (22989205537701631686681264499427024550625) (245122323133241676648064293815671418655587041) := rfl
  have hBridge3 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt4 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge8 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge10 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge9.trans hBridge8
  have hInt11 : (245122323133241676648064293815671418655587041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3837728929694783741838853843294350506156646644558582438679813659089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22989205537701631686681264499427024550625 : Int) * (151621916416135671025 : Int) * (3837728929694783741838853843294350506156646644558582438679813659089 : Int) = (3485667400510760105424039442880416922309377086893483458140625 : Int) * 245122323133241676648064293815671418655587041 * 15656382824051080178929 := rfl
  have hBridge15 : (q11EdgeS000G021082P07LogP2 * (q11EdgeS000G021082P07LogY ^ 2)) = N3.frac (3485667400510760105424039442880416922309377086893483458140625) (3837728929694783741838853843294350506156646644558582438679813659089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3837728929694783741838853843294350506156646644558582438679813659089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3837728929694783741838853843294350506156646644558582438679813659089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3485667400510760105424039442880416922309377086893483458140625 : Int) * 3837728929694783741838853843294350506156646644558582438679813659089 = (3485667400510760105424039442880416922309377086893483458140625 : Int) * 3837728929694783741838853843294350506156646644558582438679813659089 := rfl
  have hBridge19 : (q11EdgeS000G021082P07LogP2 * (q11EdgeS000G021082P07LogY ^ 2)) = q11EdgeS000G021082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P07LogY ^ 2) 2 q11EdgeS000G021082P07LogP2 q11EdgeS000G021082P07LogP3 q11EdgeS000G021082P07LogP2_exact hBridge19
theorem q11EdgeS000G021082P07LogP4_exact : (q11EdgeS000G021082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P07LogP4 := by
  have hBridge1 : q11EdgeS000G021082P07LogP4 = N3.frac (528503571254691368482267436992533768368480353478266376541766831490586483187890625) (60084953298237347618530090702891145638626383529973546381441347662871973139582644327135681) := rfl
  have hBridge2 : q11EdgeS000G021082P07LogP3 = N3.frac (3485667400510760105424039442880416922309377086893483458140625) (3837728929694783741838853843294350506156646644558582438679813659089) := rfl
  have hBridge3 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt4 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge8 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge10 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge9.trans hBridge8
  have hInt11 : (3837728929694783741838853843294350506156646644558582438679813659089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60084953298237347618530090702891145638626383529973546381441347662871973139582644327135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3485667400510760105424039442880416922309377086893483458140625 : Int) * (151621916416135671025 : Int) * (60084953298237347618530090702891145638626383529973546381441347662871973139582644327135681 : Int) = (528503571254691368482267436992533768368480353478266376541766831490586483187890625 : Int) * 3837728929694783741838853843294350506156646644558582438679813659089 * 15656382824051080178929 := rfl
  have hBridge15 : (q11EdgeS000G021082P07LogP3 * (q11EdgeS000G021082P07LogY ^ 2)) = N3.frac (528503571254691368482267436992533768368480353478266376541766831490586483187890625) (60084953298237347618530090702891145638626383529973546381441347662871973139582644327135681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60084953298237347618530090702891145638626383529973546381441347662871973139582644327135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60084953298237347618530090702891145638626383529973546381441347662871973139582644327135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (528503571254691368482267436992533768368480353478266376541766831490586483187890625 : Int) * 60084953298237347618530090702891145638626383529973546381441347662871973139582644327135681 = (528503571254691368482267436992533768368480353478266376541766831490586483187890625 : Int) * 60084953298237347618530090702891145638626383529973546381441347662871973139582644327135681 := rfl
  have hBridge19 : (q11EdgeS000G021082P07LogP3 * (q11EdgeS000G021082P07LogY ^ 2)) = q11EdgeS000G021082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P07LogY ^ 2) 3 q11EdgeS000G021082P07LogP3 q11EdgeS000G021082P07LogP4 q11EdgeS000G021082P07LogP3_exact hBridge19
theorem q11EdgeS000G021082P07LogP5_exact : (q11EdgeS000G021082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P07LogP5 := by
  have hBridge1 : q11EdgeS000G021082P07LogP5 = N3.frac (80132724306408017541123294623861143361124132817721503723847712371755317906073071713125246388681640625) (940713030802434508895486388624571908787346901148745154385256895296202007297089463529857276490556201395540265649) := rfl
  have hBridge2 : q11EdgeS000G021082P07LogP4 = N3.frac (528503571254691368482267436992533768368480353478266376541766831490586483187890625) (60084953298237347618530090702891145638626383529973546381441347662871973139582644327135681) := rfl
  have hBridge3 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt4 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge8 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge10 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge9.trans hBridge8
  have hInt11 : (60084953298237347618530090702891145638626383529973546381441347662871973139582644327135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (940713030802434508895486388624571908787346901148745154385256895296202007297089463529857276490556201395540265649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (528503571254691368482267436992533768368480353478266376541766831490586483187890625 : Int) * (151621916416135671025 : Int) * (940713030802434508895486388624571908787346901148745154385256895296202007297089463529857276490556201395540265649 : Int) = (80132724306408017541123294623861143361124132817721503723847712371755317906073071713125246388681640625 : Int) * 60084953298237347618530090702891145638626383529973546381441347662871973139582644327135681 * 15656382824051080178929 := rfl
  have hBridge15 : (q11EdgeS000G021082P07LogP4 * (q11EdgeS000G021082P07LogY ^ 2)) = N3.frac (80132724306408017541123294623861143361124132817721503723847712371755317906073071713125246388681640625) (940713030802434508895486388624571908787346901148745154385256895296202007297089463529857276490556201395540265649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (940713030802434508895486388624571908787346901148745154385256895296202007297089463529857276490556201395540265649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (940713030802434508895486388624571908787346901148745154385256895296202007297089463529857276490556201395540265649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80132724306408017541123294623861143361124132817721503723847712371755317906073071713125246388681640625 : Int) * 940713030802434508895486388624571908787346901148745154385256895296202007297089463529857276490556201395540265649 = (80132724306408017541123294623861143361124132817721503723847712371755317906073071713125246388681640625 : Int) * 940713030802434508895486388624571908787346901148745154385256895296202007297089463529857276490556201395540265649 := rfl
  have hBridge19 : (q11EdgeS000G021082P07LogP4 * (q11EdgeS000G021082P07LogY ^ 2)) = q11EdgeS000G021082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P07LogY ^ 2) 4 q11EdgeS000G021082P07LogP4 q11EdgeS000G021082P07LogP5 q11EdgeS000G021082P07LogP4_exact hBridge19
theorem q11EdgeS000G021082P07LogP6_exact : (q11EdgeS000G021082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P07LogP6 := by
  have hBridge1 : q11EdgeS000G021082P07LogP6 = N3.frac (12149877226983439697655150810017638614923552800666528057434687005717849666839500643105367825448311771408429986582275390625) (14728163337816270372390398549150722303982539854981724251392435912472844150691835158987096168276188839352791681253415569047975112309921) := rfl
  have hBridge2 : q11EdgeS000G021082P07LogP5 = N3.frac (80132724306408017541123294623861143361124132817721503723847712371755317906073071713125246388681640625) (940713030802434508895486388624571908787346901148745154385256895296202007297089463529857276490556201395540265649) := rfl
  have hBridge3 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hInt4 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge8 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge10 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge9.trans hBridge8
  have hInt11 : (940713030802434508895486388624571908787346901148745154385256895296202007297089463529857276490556201395540265649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14728163337816270372390398549150722303982539854981724251392435912472844150691835158987096168276188839352791681253415569047975112309921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80132724306408017541123294623861143361124132817721503723847712371755317906073071713125246388681640625 : Int) * (151621916416135671025 : Int) * (14728163337816270372390398549150722303982539854981724251392435912472844150691835158987096168276188839352791681253415569047975112309921 : Int) = (12149877226983439697655150810017638614923552800666528057434687005717849666839500643105367825448311771408429986582275390625 : Int) * 940713030802434508895486388624571908787346901148745154385256895296202007297089463529857276490556201395540265649 * 15656382824051080178929 := rfl
  have hBridge15 : (q11EdgeS000G021082P07LogP5 * (q11EdgeS000G021082P07LogY ^ 2)) = N3.frac (12149877226983439697655150810017638614923552800666528057434687005717849666839500643105367825448311771408429986582275390625) (14728163337816270372390398549150722303982539854981724251392435912472844150691835158987096168276188839352791681253415569047975112309921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14728163337816270372390398549150722303982539854981724251392435912472844150691835158987096168276188839352791681253415569047975112309921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14728163337816270372390398549150722303982539854981724251392435912472844150691835158987096168276188839352791681253415569047975112309921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12149877226983439697655150810017638614923552800666528057434687005717849666839500643105367825448311771408429986582275390625 : Int) * 14728163337816270372390398549150722303982539854981724251392435912472844150691835158987096168276188839352791681253415569047975112309921 = (12149877226983439697655150810017638614923552800666528057434687005717849666839500643105367825448311771408429986582275390625 : Int) * 14728163337816270372390398549150722303982539854981724251392435912472844150691835158987096168276188839352791681253415569047975112309921 := rfl
  have hBridge19 : (q11EdgeS000G021082P07LogP5 * (q11EdgeS000G021082P07LogY ^ 2)) = q11EdgeS000G021082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P07LogY ^ 2) 5 q11EdgeS000G021082P07LogP5 q11EdgeS000G021082P07LogP6 q11EdgeS000G021082P07LogP5_exact hBridge19
def q11EdgeS000G021082P07LogPositive : QI := ⟨((545016813321 : Rat) / 1099511627776), ((545016813323 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082P07LogPositive_exact : logPos q11EdgeS000G021082P07LogArgument q11EdgeS000G021082P07LogK = q11EdgeS000G021082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082P07LogArgument q11EdgeS000G021082P07LogK q11EdgeS000G021082P07LogDown q11EdgeS000G021082P07LogUp q11EdgeS000G021082P07LogY q11EdgeS000G021082P07LogH0 q11EdgeS000G021082P07LogP6 q11EdgeS000G021082P07LogPositive
    q11EdgeS000G021082P07LogDown_exact q11EdgeS000G021082P07LogUp_exact q11EdgeS000G021082P07LogY_exact q11EdgeS000G021082P07LogH0_exact q11EdgeS000G021082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P07LogDown = N3.frac (56405991591) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G021082P07LogUp = N3.frac (902495865457) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P07LogY = N3.frac (-12313485145) (125125468327) := rfl
  have hBridge7 : q11EdgeS000G021082P07LogH0 = N3.frac (654030898968093592398295338462021987281067837971245593060192767482686278466478599641831393368011281521425399097532) (651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757) := rfl
  have hBridge8 : q11EdgeS000G021082P07LogP6 = N3.frac (12149877226983439697655150810017638614923552800666528057434687005717849666839500643105367825448311771408429986582275390625) (14728163337816270372390398549150722303982539854981724251392435912472844150691835158987096168276188839352791681253415569047975112309921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (56405991591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56405991590 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (125125468327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125125468326 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12313485145 : Int) * 1 < (0 : Int) * 125125468327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12313485144 rfl
  have hBridge16 : q11EdgeS000G021082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G021082P07LogY) = N3.frac (12313485145) (125125468327) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12313485145) (125125468327))
  have hInt18 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12313485145 : Int) * (654030898968093592398295338462021987281067837971245593060192767482686278466478599641831393368011281521425399097532 : Int) * (81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539 : Int) = (-8053399758814616278966094573474854887048807762596199547293398733234496534592317617150093182831658433206484651013156688162140 : Int) * 125125468327 * 651914130346087114664572067316828332789631402496080391988983028440267991056882998226191092607955447567109404094757 := rfl
  have hBridge22 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogH0) = N3.frac (-8053399758814616278966094573474854887048807762596199547293398733234496534592317617150093182831658433206484651013156688162140) (81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8053399758814616278966094573474854887048807762596199547293398733234496534592317617150093182831658433206484651013156688162140 : Int) * (81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539 : Int) = (-16106799517629232557932189146949709774097615525192399094586797466468993069184635234300186365663316866412969302026313376324280 : Int) * 1 * 81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogH0)) = N3.frac (-16106799517629232557932189146949709774097615525192399094586797466468993069184635234300186365663316866412969302026313376324280) (81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14728163337816270372390398549150722303982539854981724251392435912472844150691835158987096168276188839352791681253415569047975112309921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1842868335240812339825803308940665456396139756585530910981452025413498205024998435323344911005345328806708626691703329445481091458819287893372167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12313485145 : Int) * (12149877226983439697655150810017638614923552800666528057434687005717849666839500643105367825448311771408429986582275390625 : Int) * (1842868335240812339825803308940665456396139756585530910981452025413498205024998435323344911005345328806708626691703329445481091458819287893372167 : Int) = (149607332748034377878079990831886910272839542721630439333947725252631271933971390268095893388418739962566338367553397342760009765625 : Int) * 125125468327 * 14728163337816270372390398549150722303982539854981724251392435912472844150691835158987096168276188839352791681253415569047975112309921 := rfl
  have hBridge32 : ((-q11EdgeS000G021082P07LogY) * q11EdgeS000G021082P07LogP6) = N3.frac (149607332748034377878079990831886910272839542721630439333947725252631271933971390268095893388418739962566338367553397342760009765625) (1842868335240812339825803308940665456396139756585530910981452025413498205024998435323344911005345328806708626691703329445481091458819287893372167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (125125468327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12313485145 : Int) * (-12313485145 : Int) * (15656382824051080178929 : Int) = (151621916416135671025 : Int) * 125125468327 * 125125468327 := rfl
  have hBridge37 : (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) = N3.frac (151621916416135671025) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G021082P07LogY ^ 2) = (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogY) := pow_two q11EdgeS000G021082P07LogY
  have hBridge39 : (q11EdgeS000G021082P07LogY ^ 2) = N3.frac (151621916416135671025) (15656382824051080178929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15656382824051080178929 - (151621916416135671025 : Int) * 1) * (15656382824051080178929 : Int) = (15504760907634944507904 : Int) * 1 * 15656382824051080178929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G021082P07LogY ^ 2)) = N3.frac (15504760907634944507904) (15656382824051080178929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1842868335240812339825803308940665456396139756585530910981452025413498205024998435323344911005345328806708626691703329445481091458819287893372167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15656382824051080178929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1825021350287008944473147102473691216528911344248194369757827080959378831016771360085473052820567315701655590250697960922903763104971129819758592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15504760907634944507904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (149607332748034377878079990831886910272839542721630439333947725252631271933971390268095893388418739962566338367553397342760009765625 : Int) * 15656382824051080178929 * (1825021350287008944473147102473691216528911344248194369757827080959378831016771360085473052820567315701655590250697960922903763104971129819758592 : Int) = (149607332748034377878079990831886910272839542721630439333947725252631271933971390268095893388418739962566338367553397342760009765625 : Int) * 1842868335240812339825803308940665456396139756585530910981452025413498205024998435323344911005345328806708626691703329445481091458819287893372167 * (15504760907634944507904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G021082P07LogY) * q11EdgeS000G021082P07LogP6) / ((1 : Rat) - (q11EdgeS000G021082P07LogY ^ 2))) = N3.frac (149607332748034377878079990831886910272839542721630439333947725252631271933971390268095893388418739962566338367553397342760009765625) (1825021350287008944473147102473691216528911344248194369757827080959378831016771360085473052820567315701655590250697960922903763104971129819758592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1825021350287008944473147102473691216528911344248194369757827080959378831016771360085473052820567315701655590250697960922903763104971129819758592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (912510675143504472236573551236845608264455672124097184878913540479689415508385680042736526410283657850827795125348980461451881552485564909879296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (149607332748034377878079990831886910272839542721630439333947725252631271933971390268095893388418739962566338367553397342760009765625 : Int) * (912510675143504472236573551236845608264455672124097184878913540479689415508385680042736526410283657850827795125348980461451881552485564909879296 : Int) = (149607332748034377878079990831886910272839542721630439333947725252631271933971390268095893388418739962566338367553397342760009765625 : Int) * 1 * 1825021350287008944473147102473691216528911344248194369757827080959378831016771360085473052820567315701655590250697960922903763104971129819758592 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G021082P07LogY) * q11EdgeS000G021082P07LogP6) / ((1 : Rat) - (q11EdgeS000G021082P07LogY ^ 2)))) = N3.frac (149607332748034377878079990831886910272839542721630439333947725252631271933971390268095893388418739962566338367553397342760009765625) (912510675143504472236573551236845608264455672124097184878913540479689415508385680042736526410283657850827795125348980461451881552485564909879296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G021082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G021082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G021082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G021082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902495865457 : Int) * 68719476736 - (56405991591 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G021082P07LogUp - q11EdgeS000G021082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902495865456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56405991591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (902495865456 : Int) = (1 : Int) * 1099511627776 * (56405991591 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G021082P07LogUp - q11EdgeS000G021082P07LogDown) / q11EdgeS000G021082P07LogDown) = N3.frac (1) (902495865456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (912510675143504472236573551236845608264455672124097184878913540479689415508385680042736526410283657850827795125348980461451881552485564909879296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7807035776227760484690684827248567981818120750395053692852926957437342777127299707032301392621315739390415580516874610614643875504598722006745088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16106799517629232557932189146949709774097615525192399094586797466468993069184635234300186365663316866412969302026313376324280 : Int) * 912510675143504472236573551236845608264455672124097184878913540479689415508385680042736526410283657850827795125348980461451881552485564909879296 - (149607332748034377878079990831886910272839542721630439333947725252631271933971390268095893388418739962566338367553397342760009765625 : Int) * 81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539) * (7807035776227760484690684827248567981818120750395053692852926957437342777127299707032301392621315739390415580516874610614643875504598722006745088 : Int) = (-1541556021655916431737388100799481396774252707837701038498807597675219307910558607614324841095204042940194327504480139300369511138447766064581885 : Int) * 81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539 * 912510675143504472236573551236845608264455672124097184878913540479689415508385680042736526410283657850827795125348980461451881552485564909879296 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P07LogY) * q11EdgeS000G021082P07LogP6) / ((1 : Rat) - (q11EdgeS000G021082P07LogY ^ 2))))) = N3.frac (-1541556021655916431737388100799481396774252707837701038498807597675219307910558607614324841095204042940194327504480139300369511138447766064581885) (7807035776227760484690684827248567981818120750395053692852926957437342777127299707032301392621315739390415580516874610614643875504598722006745088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G021082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7807035776227760484690684827248567981818120750395053692852926957437342777127299707032301392621315739390415580516874610614643875504598722006745088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3722684753526573412270872510551723471554813742826010557581389883726760281146669248119497963247926587767799177416264825160333574058818207744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1541556021655916431737388100799481396774252707837701038498807597675219307910558607614324841095204042940194327504480139300369511138447766064581885 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7807035776227760484690684827248567981818120750395053692852926957437342777127299707032301392621315739390415580516874610614643875504598722006745088) * (3722684753526573412270872510551723471554813742826010557581389883726760281146669248119497963247926587767799177416264825160333574058818207744000000000000000000000 : Int) = (1845297248443117069859903038569327385898874070428572258209329339337022557928538787869823905449976550966658493786560452774766916514513050340024934829016440134623 : Int) * 7807035776227760484690684827248567981818120750395053692852926957437342777127299707032301392621315739390415580516874610614643875504598722006745088 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P07LogY) * q11EdgeS000G021082P07LogP6) / ((1 : Rat) - (q11EdgeS000G021082P07LogY ^ 2))))) + ((q11EdgeS000G021082P07LogK : Rat) * L2.lo)) = N3.frac (1845297248443117069859903038569327385898874070428572258209329339337022557928538787869823905449976550966658493786560452774766916514513050340024934829016440134623) (3722684753526573412270872510551723471554813742826010557581389883726760281146669248119497963247926587767799177416264825160333574058818207744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (912510675143504472236573551236845608264455672124097184878913540479689415508385680042736526410283657850827795125348980461451881552485564909879296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (70263321986049844362216163445237111836363086753555483235676342616936084994145697363290712533591841654513740224651871495531794879541388498060705792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16106799517629232557932189146949709774097615525192399094586797466468993069184635234300186365663316866412969302026313376324280 : Int) * 912510675143504472236573551236845608264455672124097184878913540479689415508385680042736526410283657850827795125348980461451881552485564909879296 + (149607332748034377878079990831886910272839542721630439333947725252631271933971390268095893388418739962566338367553397342760009765625 : Int) * 81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539) * (70263321986049844362216163445237111836363086753555483235676342616936084994145697363290712533591841654513740224651871495531794879541388498060705792 : Int) = (-13874004194880208356393295613002108252380163786357292056910137291419545821506122252651091975755549618879932461586086037594722377055244853077330715 : Int) * 81571060868543072814344729438060715428565239607027895829463240458043292726379932849896070739966253182785456949002361110261539 * 912510675143504472236573551236845608264455672124097184878913540479689415508385680042736526410283657850827795125348980461451881552485564909879296 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P07LogY) * q11EdgeS000G021082P07LogP6) / ((1 : Rat) - (q11EdgeS000G021082P07LogY ^ 2))))) = N3.frac (-13874004194880208356393295613002108252380163786357292056910137291419545821506122252651091975755549618879932461586086037594722377055244853077330715) (70263321986049844362216163445237111836363086753555483235676342616936084994145697363290712533591841654513740224651871495531794879541388498060705792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (70263321986049844362216163445237111836363086753555483235676342616936084994145697363290712533591841654513740224651871495531794879541388498060705792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902495865456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (70263321986049844362216163445237111836363086753555483235676342616936084994145697363290712533591841654513740224651871495531794879541388498060705792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13874004194880208356393295613002108252380163786357292056910137291419545821506122252651091975755549618879932461586086037594722377055244853077330715 : Int) * 902495865456 + (1 : Int) * 70263321986049844362216163445237111836363086753555483235676342616936084994145697363290712533591841654513740224651871495531794879541388498060705792) * (70263321986049844362216163445237111836363086753555483235676342616936084994145697363290712533591841654513740224651871495531794879541388498060705792 : Int) = (-13874004194802353903342091645689895520689843957373280872840228690453492619061348918781768311741998574251697444349703938087971025767388061963635483 : Int) * 70263321986049844362216163445237111836363086753555483235676342616936084994145697363290712533591841654513740224651871495531794879541388498060705792 * 902495865456 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P07LogY) * q11EdgeS000G021082P07LogP6) / ((1 : Rat) - (q11EdgeS000G021082P07LogY ^ 2))))) + ((q11EdgeS000G021082P07LogUp - q11EdgeS000G021082P07LogDown) / q11EdgeS000G021082P07LogDown)) = N3.frac (-13874004194802353903342091645689895520689843957373280872840228690453492619061348918781768311741998574251697444349703938087971025767388061963635483) (70263321986049844362216163445237111836363086753555483235676342616936084994145697363290712533591841654513740224651871495531794879541388498060705792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G021082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (70263321986049844362216163445237111836363086753555483235676342616936084994145697363290712533591841654513740224651871495531794879541388498060705792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (33504162781739160710437852594965511243993323685434095018232508953540842530320023233075481669231339289910192596746383426443002166529363869696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13874004194802353903342091645689895520689843957373280872840228690453492619061348918781768311741998574251697444349703938087971025767388061963635483 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 70263321986049844362216163445237111836363086753555483235676342616936084994145697363290712533591841654513740224651871495531794879541388498060705792) * (33504162781739160710437852594965511243993323685434095018232508953540842530320023233075481669231339289910192596746383426443002166529363869696000000000000000000000 : Int) = (16607675236036163628569690216907103294646266254204776812324192885981023987776715124556104578861735593742757014168484018892021279918427637592930329331595782112553 : Int) * 70263321986049844362216163445237111836363086753555483235676342616936084994145697363290712533591841654513740224651871495531794879541388498060705792 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P07LogY) * q11EdgeS000G021082P07LogP6) / ((1 : Rat) - (q11EdgeS000G021082P07LogY ^ 2))))) + ((q11EdgeS000G021082P07LogUp - q11EdgeS000G021082P07LogDown) / q11EdgeS000G021082P07LogDown)) + ((q11EdgeS000G021082P07LogK : Rat) * L2.hi)) = N3.frac (16607675236036163628569690216907103294646266254204776812324192885981023987776715124556104578861735593742757014168484018892021279918427637592930329331595782112553) (33504162781739160710437852594965511243993323685434095018232508953540842530320023233075481669231339289910192596746383426443002166529363869696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3722684753526573412270872510551723471554813742826010557581389883726760281146669248119497963247926587767799177416264825160333574058818207744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545016813321 : Int) * 3722684753526573412270872510551723471554813742826010557581389883726760281146669248119497963247926587767799177416264825160333574058818207744000000000000000000000 ≤ (1845297248443117069859903038569327385898874070428572258209329339337022557928538787869823905449976550966658493786560452774766916514513050340024934829016440134623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540173376557404441730390283921962809829250518864389320898737407407227912628194136046311368625780433859700019103320848960888903468401820456182329484191306088448 rfl
  have hInt115 : (1845297248443117069859903038569327385898874070428572258209329339337022557928538787869823905449976550966658493786560452774766916514513050340024934829016440134623 : Int) * 1099511627776 < ((545016813321 : Int)+1) * 3722684753526573412270872510551723471554813742826010557581389883726760281146669248119497963247926587767799177416264825160333574058818207744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3182511376969168970540482226629760661725563223961621236682652476319532368518475112073186594622146153908099158312943976199444670590416387287817670515808693911551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P07LogY) * q11EdgeS000G021082P07LogP6) / ((1 : Rat) - (q11EdgeS000G021082P07LogY ^ 2))))) + ((q11EdgeS000G021082P07LogK : Rat) * L2.lo))) = N3.frac (545016813321) 1099511627776 := root129_rdn_cert (545016813321 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (33504162781739160710437852594965511243993323685434095018232508953540842530320023233075481669231339289910192596746383426443002166529363869696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545016813323 : Int)-1) * 33504162781739160710437852594965511243993323685434095018232508953540842530320023233075481669231339289910192596746383426443002166529363869696000000000000000000000 < (16607675236036163628569690216907103294646266254204776812324192885981023987776715124556104578861735593742757014168484018892021279918427637592930329331595782112553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24254901833282744414720340977687466402837142267316259166731911197652546491118446087264066915589128212441278221888223193365447506752671983030636458228973073072127 rfl
  have hInt119 : (16607675236036163628569690216907103294646266254204776812324192885981023987776715124556104578861735593742757014168484018892021279918427637592930329331595782112553 : Int) * 1099511627776 ≤ (545016813323 : Int) * 33504162781739160710437852594965511243993323685434095018232508953540842530320023233075481669231339289910192596746383426443002166529363869696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9249260948456416295717511617278044841156181418117835851500597755888296039201577145811414753642211077468914374858160233077554659776691886665363541771026926927872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P07LogY) * q11EdgeS000G021082P07LogP6) / ((1 : Rat) - (q11EdgeS000G021082P07LogY ^ 2))))) + ((q11EdgeS000G021082P07LogUp - q11EdgeS000G021082P07LogDown) / q11EdgeS000G021082P07LogDown)) + ((q11EdgeS000G021082P07LogK : Rat) * L2.hi))) = N3.frac (545016813323) 1099511627776 := root129_rup_cert (545016813323 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G021082P07LogPositive.lo = N3.frac (545016813321) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G021082P07LogPositive.hi = N3.frac (545016813323) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545016813321 : Int) * 1099511627776 = (545016813321 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P07LogY) * q11EdgeS000G021082P07LogP6) / ((1 : Rat) - (q11EdgeS000G021082P07LogY ^ 2))))) + ((q11EdgeS000G021082P07LogK : Rat) * L2.lo))) = q11EdgeS000G021082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545016813323 : Int) * 1099511627776 = (545016813323 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G021082P07LogY * q11EdgeS000G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P07LogY) * q11EdgeS000G021082P07LogP6) / ((1 : Rat) - (q11EdgeS000G021082P07LogY ^ 2))))) + ((q11EdgeS000G021082P07LogUp - q11EdgeS000G021082P07LogDown) / q11EdgeS000G021082P07LogDown)) + ((q11EdgeS000G021082P07LogK : Rat) * L2.hi))) = q11EdgeS000G021082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G021082P07LogValue : QI := ⟨((545016813321 : Rat) / 1099511627776), ((545016813323 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082P07LogValue_exact : logI q11EdgeS000G021082P07LogArgument = q11EdgeS000G021082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082P07LogArgument q11EdgeS000G021082P07LogK q11EdgeS000G021082P07LogPositive q11EdgeS000G021082P07LogValue q11EdgeS000G021082P07LogK_exact q11EdgeS000G021082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P07LogArgument = N3.frac (2506291985592553934463950769925046389529) (1526709033379347515414867536877531640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1526709033379347515414867536877531640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1526709033379347515414867536877531640624 rfl
  have hInt7 : (0 : Int) * 1526709033379347515414867536877531640625 < (2506291985592553934463950769925046389529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2506291985592553934463950769925046389528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P07LogPositive.lo = N3.frac (545016813321) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G021082P07LogPositive.hi = N3.frac (545016813323) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G021082P07LogValue.lo = N3.frac (545016813321) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G021082P07LogValue.hi = N3.frac (545016813323) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (545016813321 : Int) * 1099511627776 = (545016813321 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G021082P07LogPositive.lo = q11EdgeS000G021082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (545016813323 : Int) * 1099511627776 = (545016813323 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G021082P07LogPositive.hi = q11EdgeS000G021082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082P07AtanMagnitude : Rat := ((50041139542504047227 : Rat) / 1475241973437500000)
def q11EdgeS000G021082P07AtanReduced : Rat := ((1475241973437500000 : Rat) / 50041139542504047227)
def q11EdgeS000G021082P07AtanRatio : Rat := ((1475241973437500000 : Rat) / 50041139542504047227)
def q11EdgeS000G021082P07AtanDown : Rat := ((4051780491 : Rat) / 137438953472)
def q11EdgeS000G021082P07AtanUp : Rat := ((32414243929 : Rat) / 1099511627776)
def q11EdgeS000G021082P07AtanIndex : Nat := 0
theorem q11EdgeS000G021082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082P07AtanArgument = q11EdgeS000G021082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082P07AtanArgument = N3.frac (50041139542504047227) (1475241973437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1475241973437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1475241973437499999 rfl
  have hInt5 : (0 : Int) * 1475241973437500000 ≤ (50041139542504047227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50041139542504047227 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082P07AtanMagnitude = N3.frac (50041139542504047227) (1475241973437500000) := rfl
  have hInt8 : (1475241973437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1475241973437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50041139542504047227 : Int) * 1475241973437500000 = (50041139542504047227 : Int) * 1475241973437500000 := rfl
  have hBridge11 : q11EdgeS000G021082P07AtanArgument = q11EdgeS000G021082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082P07AtanMagnitude = q11EdgeS000G021082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G021082P07AtanMagnitude = N3.frac (50041139542504047227) (1475241973437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1475241973437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1475241973437499999 rfl
  have hInt5 : (1 : Int) * 1475241973437500000 < (50041139542504047227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48565897569066547226 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1475241973437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50041139542504047227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50041139542504047227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1475241973437500000 * (50041139542504047227 : Int) = (1475241973437500000 : Int) * 1 * (50041139542504047227 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082P07AtanMagnitude) = N3.frac (1475241973437500000) (50041139542504047227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082P07AtanReduced = N3.frac (1475241973437500000) (50041139542504047227) := rfl
  have hInt14 : (50041139542504047227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (50041139542504047227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1475241973437500000 : Int) * 50041139542504047227 = (1475241973437500000 : Int) * 50041139542504047227 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082P07AtanMagnitude) = q11EdgeS000G021082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082P07AtanIndex_exact : atIdx q11EdgeS000G021082P07AtanReduced = q11EdgeS000G021082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G021082P07AtanReduced = N3.frac (1475241973437500000) (50041139542504047227) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (50041139542504047227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50041139542504047226 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1475241973437500000 : Int) * 8 < (1 : Int) * 50041139542504047227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38239203755004047226 rfl
  have hBridge13 : q11EdgeS000G021082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082P07AtanIndex]
theorem q11EdgeS000G021082P07AtanRatio_exact : (q11EdgeS000G021082P07AtanReduced - (q11EdgeS000G021082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082P07AtanReduced * ((q11EdgeS000G021082P07AtanIndex : Rat) / 4)) = q11EdgeS000G021082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G021082P07AtanReduced = N3.frac (1475241973437500000) (50041139542504047227) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (50041139542504047227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50041139542504047227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1475241973437500000 : Int) * 1 - (0 : Int) * 50041139542504047227) * (50041139542504047227 : Int) = (1475241973437500000 : Int) * 50041139542504047227 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082P07AtanReduced - ((q11EdgeS000G021082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1475241973437500000) (50041139542504047227) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (50041139542504047227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1475241973437500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 50041139542504047227 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082P07AtanReduced * ((q11EdgeS000G021082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082P07AtanReduced * ((q11EdgeS000G021082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (50041139542504047227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50041139542504047227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1475241973437500000 : Int) * 1 * (50041139542504047227 : Int) = (1475241973437500000 : Int) * 50041139542504047227 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P07AtanReduced - ((q11EdgeS000G021082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P07AtanReduced * ((q11EdgeS000G021082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1475241973437500000) (50041139542504047227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082P07AtanRatio = N3.frac (1475241973437500000) (50041139542504047227) := rfl
  have hInt35 : (50041139542504047227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50041139542504047227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1475241973437500000 : Int) * 50041139542504047227 = (1475241973437500000 : Int) * 50041139542504047227 := rfl
  have hBridge38 : ((q11EdgeS000G021082P07AtanReduced - ((q11EdgeS000G021082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P07AtanReduced * ((q11EdgeS000G021082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082P07AtanDown_exact : rdn q11EdgeS000G021082P07AtanRatio = q11EdgeS000G021082P07AtanDown := by
  have hBridge1 : q11EdgeS000G021082P07AtanRatio = N3.frac (1475241973437500000) (50041139542504047227) := rfl
  have hInt2 : 0 < (50041139542504047227 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32414243928 : Int) * 50041139542504047227 ≤ (1475241973437500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11931668456790012344 rfl
  have hInt4 : (1475241973437500000 : Int) * 1099511627776 < ((32414243928 : Int)+1) * 50041139542504047227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38109471085714034882 rfl
  have hBridge5 : (rdn q11EdgeS000G021082P07AtanRatio) = N3.frac (32414243928) 1099511627776 := root129_rdn_cert (32414243928 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32414243928 : Int) * 137438953472 = (4051780491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082P07AtanRatio) = q11EdgeS000G021082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082P07AtanUp_exact : rup q11EdgeS000G021082P07AtanRatio = q11EdgeS000G021082P07AtanUp := by
  have hBridge1 : q11EdgeS000G021082P07AtanRatio = N3.frac (1475241973437500000) (50041139542504047227) := rfl
  have hInt2 : 0 < (50041139542504047227 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32414243929 : Int)-1) * 50041139542504047227 < (1475241973437500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11931668456790012343 rfl
  have hInt4 : (1475241973437500000 : Int) * 1099511627776 ≤ (32414243929 : Int) * 50041139542504047227 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38109471085714034883 rfl
  have hBridge5 : (rup q11EdgeS000G021082P07AtanRatio) = N3.frac (32414243929) 1099511627776 := root129_rup_cert (32414243929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P07AtanUp = N3.frac (32414243929) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32414243929 : Int) * 1099511627776 = (32414243929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082P07AtanRatio) = q11EdgeS000G021082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082P07AtanH0 : Rat := ((84147394179644867409260647303107136826673030436234863118415382938955695379026401851279072339389945220389626849823 : Rat) / (35 * 2 ^ 370))
def q11EdgeS000G021082P07AtanH1 : Rat := ((4453693992763444207446794448038011803106902297636531393081929573055320966792740182732549371 : Rat) / (105 * 2 ^ 296))
def q11EdgeS000G021082P07AtanH2 : Rat := ((47150637678606408354793624052766161727394618638594983531289123884623 : Rat) / (35 * 2 ^ 222))
def q11EdgeS000G021082P07AtanH3 : Rat := ((356570900393212098733322642448087717013419621 : Rat) / (7 * 2 ^ 148))
def q11EdgeS000G021082P07AtanH4 : Rat := ((18876033901812650508445 : Rat) / (9 * 2 ^ 74))
def q11EdgeS000G021082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P07AtanP1 : Rat := ((16416925147248201081 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G021082P07AtanP2 : Rat := ((269515431290350368745424571590609568561 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G021082P07AtanP3 : Rat := ((4424614661521997648489929676928943007640652687832783814441 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G021082P07AtanP4 : Rat := ((72638567703623570631167402011071008757693388665058970790976687137810559610721 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G021082P07AtanP5 : Rat := ((1192501928793708810743073841889945617547943220432471343949544439242541469388791492569582891389401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G021082P07AtanP6 : Rat := ((19577214902955421818304616263826605556005181118952615098480123078864692420276719388194875474691000987528901920142481 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G021082P07AtanH6_exact : hsum (-q11EdgeS000G021082P07AtanDown ^ 2) 6 0 = q11EdgeS000G021082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge8 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (-16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082P07AtanH5_exact : hsum (-q11EdgeS000G021082P07AtanDown ^ 2) 5 1 = q11EdgeS000G021082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge8 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (-16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16416925147248201081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH6)) = q11EdgeS000G021082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P07AtanDown ^ 2) 5 0 q11EdgeS000G021082P07AtanH6 q11EdgeS000G021082P07AtanH5 q11EdgeS000G021082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f6bf78b28d2480c8 : q11EdgeS000G021082P07AtanH4 = N3.frac (18876033901812650508445) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanH4_exact : hsum (-q11EdgeS000G021082P07AtanDown ^ 2) 4 2 = q11EdgeS000G021082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge8 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (-16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P07AtanH4 = N3.frac (18876033901812650508445) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f6bf78b28d2480c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-16416925147248201081 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-1492447740658927371 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH5) = N3.frac (-1492447740658927371) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-1492447740658927371 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18876033901812650508445 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH5)) = N3.frac (18876033901812650508445) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18876033901812650508445 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18876033901812650508445 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH5)) = q11EdgeS000G021082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P07AtanDown ^ 2) 4 1 q11EdgeS000G021082P07AtanH5 q11EdgeS000G021082P07AtanH4 q11EdgeS000G021082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7a52e37d7a8bf33c : q11EdgeS000G021082P07AtanH3 = N3.frac (356570900393212098733322642448087717013419621) (((7 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanH3_exact : hsum (-q11EdgeS000G021082P07AtanDown ^ 2) 3 3 = q11EdgeS000G021082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge8 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (-16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P07AtanH3 = N3.frac (356570900393212098733322642448087717013419621) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7a52e37d7a8bf33c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P07AtanH4 = N3.frac (18876033901812650508445) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f6bf78b28d2480c8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-16416925147248201081 : Int) * (18876033901812650508445 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (-34431826182553075892692844898009583181005 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH4) = N3.frac (-34431826182553075892692844898009583181005) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 148 : Nat) : Int) + (-34431826182553075892692844898009583181005 : Int) * 7) * (((7 * 2 ^ 148 : Nat) : Int) : Int) = (356570900393212098733322642448087717013419621 : Int) * 7 * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH4)) = N3.frac (356570900393212098733322642448087717013419621) (((7 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (356570900393212098733322642448087717013419621 : Int) * ((7 * 2 ^ 148 : Nat) : Int) = (356570900393212098733322642448087717013419621 : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH4)) = q11EdgeS000G021082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P07AtanDown ^ 2) 3 2 q11EdgeS000G021082P07AtanH4 q11EdgeS000G021082P07AtanH3 q11EdgeS000G021082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2348b3d82f4dace4 : q11EdgeS000G021082P07AtanH2 = N3.frac (47150637678606408354793624052766161727394618638594983531289123884623) (((35 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanH2_exact : hsum (-q11EdgeS000G021082P07AtanDown ^ 2) 2 4 = q11EdgeS000G021082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge8 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (-16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P07AtanH2 = N3.frac (47150637678606408354793624052766161727394618638594983531289123884623) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2348b3d82f4dace4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P07AtanH3 = N3.frac (356570900393212098733322642448087717013419621) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7a52e37d7a8bf33c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-16416925147248201081 : Int) * (356570900393212098733322642448087717013419621 : Int) * (((7 * 2 ^ 222 : Nat) : Int) : Int) = (-5853797781442257174730469903638390294076820170203662128438810301 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH3) = N3.frac (-5853797781442257174730469903638390294076820170203662128438810301) (((7 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 222 : Nat) : Int) + (-5853797781442257174730469903638390294076820170203662128438810301 : Int) * 5) * (((35 * 2 ^ 222 : Nat) : Int) : Int) = (47150637678606408354793624052766161727394618638594983531289123884623 : Int) * 5 * ((7 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH3)) = N3.frac (47150637678606408354793624052766161727394618638594983531289123884623) (((35 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (47150637678606408354793624052766161727394618638594983531289123884623 : Int) * ((35 * 2 ^ 222 : Nat) : Int) = (47150637678606408354793624052766161727394618638594983531289123884623 : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH3)) = q11EdgeS000G021082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P07AtanDown ^ 2) 2 3 q11EdgeS000G021082P07AtanH3 q11EdgeS000G021082P07AtanH2 q11EdgeS000G021082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_45f584271a432c17 : q11EdgeS000G021082P07AtanH1 = N3.frac (4453693992763444207446794448038011803106902297636531393081929573055320966792740182732549371) (((105 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanH1_exact : hsum (-q11EdgeS000G021082P07AtanDown ^ 2) 1 5 = q11EdgeS000G021082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge8 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (-16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P07AtanH1 = N3.frac (4453693992763444207446794448038011803106902297636531393081929573055320966792740182732549371) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_45f584271a432c17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P07AtanH2 = N3.frac (47150637678606408354793624052766161727394618638594983531289123884623) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2348b3d82f4dace4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-16416925147248201081 : Int) * (47150637678606408354793624052766161727394618638594983531289123884623 : Int) * (((35 * 2 ^ 296 : Nat) : Int) : Int) = (-774068489414702088476831785834308064394937835901385061542553302462708813186287347877463 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH2) = N3.frac (-774068489414702088476831785834308064394937835901385061542553302462708813186287347877463) (((35 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 296 : Nat) : Int) + (-774068489414702088476831785834308064394937835901385061542553302462708813186287347877463 : Int) * 3) * (((105 * 2 ^ 296 : Nat) : Int) : Int) = (4453693992763444207446794448038011803106902297636531393081929573055320966792740182732549371 : Int) * 3 * ((35 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH2)) = N3.frac (4453693992763444207446794448038011803106902297636531393081929573055320966792740182732549371) (((105 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (4453693992763444207446794448038011803106902297636531393081929573055320966792740182732549371 : Int) * ((105 * 2 ^ 296 : Nat) : Int) = (4453693992763444207446794448038011803106902297636531393081929573055320966792740182732549371 : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH2)) = q11EdgeS000G021082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P07AtanDown ^ 2) 1 4 q11EdgeS000G021082P07AtanH2 q11EdgeS000G021082P07AtanH1 q11EdgeS000G021082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1dc3c3624cf62caa : q11EdgeS000G021082P07AtanH0 = N3.frac (84147394179644867409260647303107136826673030436234863118415382938955695379026401851279072339389945220389626849823) (((35 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanH0_exact : hsum (-q11EdgeS000G021082P07AtanDown ^ 2) 0 6 = q11EdgeS000G021082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge8 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (-16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P07AtanH0 = N3.frac (84147394179644867409260647303107136826673030436234863118415382938955695379026401851279072339389945220389626849823) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1dc3c3624cf62caa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P07AtanH1 = N3.frac (4453693992763444207446794448038011803106902297636531393081929573055320966792740182732549371) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_45f584271a432c17
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-16416925147248201081 : Int) * (4453693992763444207446794448038011803106902297636531393081929573055320966792740182732549371 : Int) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (-24371986969315478298337285822702234471432116639321047733925480758676081081164762459899762720165096274922690017 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH1) = N3.frac (-24371986969315478298337285822702234471432116639321047733925480758676081081164762459899762720165096274922690017) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 370 : Nat) : Int) + (-24371986969315478298337285822702234471432116639321047733925480758676081081164762459899762720165096274922690017 : Int) * 1) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (84147394179644867409260647303107136826673030436234863118415382938955695379026401851279072339389945220389626849823 : Int) * 1 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH1)) = N3.frac (84147394179644867409260647303107136826673030436234863118415382938955695379026401851279072339389945220389626849823) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (84147394179644867409260647303107136826673030436234863118415382938955695379026401851279072339389945220389626849823 : Int) * ((35 * 2 ^ 370 : Nat) : Int) = (84147394179644867409260647303107136826673030436234863118415382938955695379026401851279072339389945220389626849823 : Int) * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P07AtanDown ^ 2)) * q11EdgeS000G021082P07AtanH1)) = q11EdgeS000G021082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P07AtanDown ^ 2) 0 5 q11EdgeS000G021082P07AtanH1 q11EdgeS000G021082P07AtanH0 q11EdgeS000G021082P07AtanH1_exact hBridge33
theorem q11EdgeS000G021082P07AtanP0_exact : (q11EdgeS000G021082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G021082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d007b36ceee15341 : q11EdgeS000G021082P07AtanP1 = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanP1_exact : (q11EdgeS000G021082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G021082P07AtanP1 = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d007b36ceee15341
  have hBridge2 : q11EdgeS000G021082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge10 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16416925147248201081 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P07AtanP0 * (q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16416925147248201081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (16416925147248201081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P07AtanP0 * (q11EdgeS000G021082P07AtanDown ^ 2)) = q11EdgeS000G021082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P07AtanDown ^ 2) 0 q11EdgeS000G021082P07AtanP0 q11EdgeS000G021082P07AtanP1 q11EdgeS000G021082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a5a657668570ba0a : q11EdgeS000G021082P07AtanP2 = N3.frac (269515431290350368745424571590609568561) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanP2_exact : (q11EdgeS000G021082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G021082P07AtanP2 = N3.frac (269515431290350368745424571590609568561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a5a657668570ba0a
  have hBridge2 : q11EdgeS000G021082P07AtanP1 = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d007b36ceee15341
  have hBridge3 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge10 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16416925147248201081 : Int) * (16416925147248201081 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (269515431290350368745424571590609568561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P07AtanP1 * (q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (269515431290350368745424571590609568561) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269515431290350368745424571590609568561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (269515431290350368745424571590609568561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P07AtanP1 * (q11EdgeS000G021082P07AtanDown ^ 2)) = q11EdgeS000G021082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P07AtanDown ^ 2) 1 q11EdgeS000G021082P07AtanP1 q11EdgeS000G021082P07AtanP2 q11EdgeS000G021082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bd76db4b69c0d918 : q11EdgeS000G021082P07AtanP3 = N3.frac (4424614661521997648489929676928943007640652687832783814441) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanP3_exact : (q11EdgeS000G021082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G021082P07AtanP3 = N3.frac (4424614661521997648489929676928943007640652687832783814441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bd76db4b69c0d918
  have hBridge2 : q11EdgeS000G021082P07AtanP2 = N3.frac (269515431290350368745424571590609568561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a5a657668570ba0a
  have hBridge3 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge10 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (269515431290350368745424571590609568561 : Int) * (16416925147248201081 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (4424614661521997648489929676928943007640652687832783814441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P07AtanP2 * (q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (4424614661521997648489929676928943007640652687832783814441) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4424614661521997648489929676928943007640652687832783814441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (4424614661521997648489929676928943007640652687832783814441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P07AtanP2 * (q11EdgeS000G021082P07AtanDown ^ 2)) = q11EdgeS000G021082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P07AtanDown ^ 2) 2 q11EdgeS000G021082P07AtanP2 q11EdgeS000G021082P07AtanP3 q11EdgeS000G021082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_50d3079d85642214 : q11EdgeS000G021082P07AtanP4 = N3.frac (72638567703623570631167402011071008757693388665058970790976687137810559610721) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanP4_exact : (q11EdgeS000G021082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G021082P07AtanP4 = N3.frac (72638567703623570631167402011071008757693388665058970790976687137810559610721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_50d3079d85642214
  have hBridge2 : q11EdgeS000G021082P07AtanP3 = N3.frac (4424614661521997648489929676928943007640652687832783814441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bd76db4b69c0d918
  have hBridge3 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge10 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4424614661521997648489929676928943007640652687832783814441 : Int) * (16416925147248201081 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (72638567703623570631167402011071008757693388665058970790976687137810559610721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P07AtanP3 * (q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (72638567703623570631167402011071008757693388665058970790976687137810559610721) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72638567703623570631167402011071008757693388665058970790976687137810559610721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (72638567703623570631167402011071008757693388665058970790976687137810559610721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P07AtanP3 * (q11EdgeS000G021082P07AtanDown ^ 2)) = q11EdgeS000G021082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P07AtanDown ^ 2) 3 q11EdgeS000G021082P07AtanP3 q11EdgeS000G021082P07AtanP4 q11EdgeS000G021082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0adf01a2d1c41aed : q11EdgeS000G021082P07AtanP5 = N3.frac (1192501928793708810743073841889945617547943220432471343949544439242541469388791492569582891389401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanP5_exact : (q11EdgeS000G021082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G021082P07AtanP5 = N3.frac (1192501928793708810743073841889945617547943220432471343949544439242541469388791492569582891389401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0adf01a2d1c41aed
  have hBridge2 : q11EdgeS000G021082P07AtanP4 = N3.frac (72638567703623570631167402011071008757693388665058970790976687137810559610721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_50d3079d85642214
  have hBridge3 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge10 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72638567703623570631167402011071008757693388665058970790976687137810559610721 : Int) * (16416925147248201081 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1192501928793708810743073841889945617547943220432471343949544439242541469388791492569582891389401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P07AtanP4 * (q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (1192501928793708810743073841889945617547943220432471343949544439242541469388791492569582891389401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1192501928793708810743073841889945617547943220432471343949544439242541469388791492569582891389401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1192501928793708810743073841889945617547943220432471343949544439242541469388791492569582891389401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P07AtanP4 * (q11EdgeS000G021082P07AtanDown ^ 2)) = q11EdgeS000G021082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P07AtanDown ^ 2) 4 q11EdgeS000G021082P07AtanP4 q11EdgeS000G021082P07AtanP5 q11EdgeS000G021082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7f4169e402a86b74 : q11EdgeS000G021082P07AtanP6 = N3.frac (19577214902955421818304616263826605556005181118952615098480123078864692420276719388194875474691000987528901920142481) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanP6_exact : (q11EdgeS000G021082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G021082P07AtanP6 = N3.frac (19577214902955421818304616263826605556005181118952615098480123078864692420276719388194875474691000987528901920142481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7f4169e402a86b74
  have hBridge2 : q11EdgeS000G021082P07AtanP5 = N3.frac (1192501928793708810743073841889945617547943220432471343949544439242541469388791492569582891389401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0adf01a2d1c41aed
  have hBridge3 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4051780491 : Int) * (4051780491 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (16416925147248201081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P07AtanDown ^ 2) = (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanDown) := pow_two q11EdgeS000G021082P07AtanDown
  have hBridge10 : (q11EdgeS000G021082P07AtanDown ^ 2) = N3.frac (16416925147248201081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1192501928793708810743073841889945617547943220432471343949544439242541469388791492569582891389401 : Int) * (16416925147248201081 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (19577214902955421818304616263826605556005181118952615098480123078864692420276719388194875474691000987528901920142481 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P07AtanP5 * (q11EdgeS000G021082P07AtanDown ^ 2)) = N3.frac (19577214902955421818304616263826605556005181118952615098480123078864692420276719388194875474691000987528901920142481) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19577214902955421818304616263826605556005181118952615098480123078864692420276719388194875474691000987528901920142481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (19577214902955421818304616263826605556005181118952615098480123078864692420276719388194875474691000987528901920142481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P07AtanP5 * (q11EdgeS000G021082P07AtanDown ^ 2)) = q11EdgeS000G021082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P07AtanDown ^ 2) 5 q11EdgeS000G021082P07AtanP5 q11EdgeS000G021082P07AtanP6 q11EdgeS000G021082P07AtanP5_exact hBridge19
def q11EdgeS000G021082P07AtanSeries : QI := ⟨((83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871 : Rat) / (455 * 2 ^ 481)), ((83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS000G021082P07AtanShifted : QI := ⟨((83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871 : Rat) / (455 * 2 ^ 481)), ((83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS000G021082P07AtanPositive : QI := ⟨((83514793792556807271340007657618894783777687114023572801883480238919685280168252718149071915529491378891537287855481669783921578865952220170942299339646930308211 : Rat) / (8678436279296875 * 2 ^ 481)), ((83514793792606087143233434103418168478231192169925674178862821793928021182639239262504781614294425884980391807589102825305632557905783639645175476893601277883277 : Rat) / (8678436279296875 * 2 ^ 481))⟩
def q11EdgeS000G021082P07AtanValue : QI := ⟨((847351983907 : Rat) / 549755813888), ((211837995977 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_62af0844df8d4272 : q11EdgeS000G021082P07AtanSeries.lo = N3.frac (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e79c3b0147864d9 : q11EdgeS000G021082P07AtanSeries.hi = N3.frac (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanSeries_exact : atser q11EdgeS000G021082P07AtanRatio = q11EdgeS000G021082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082P07AtanRatio q11EdgeS000G021082P07AtanDown q11EdgeS000G021082P07AtanUp q11EdgeS000G021082P07AtanH0 q11EdgeS000G021082P07AtanP6 q11EdgeS000G021082P07AtanSeries
    q11EdgeS000G021082P07AtanDown_exact q11EdgeS000G021082P07AtanUp_exact q11EdgeS000G021082P07AtanH0_exact q11EdgeS000G021082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P07AtanDown = N3.frac (4051780491) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G021082P07AtanUp = N3.frac (32414243929) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P07AtanH0 = N3.frac (84147394179644867409260647303107136826673030436234863118415382938955695379026401851279072339389945220389626849823) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1dc3c3624cf62caa
  have hBridge7 : q11EdgeS000G021082P07AtanP6 = N3.frac (19577214902955421818304616263826605556005181118952615098480123078864692420276719388194875474691000987528901920142481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7f4169e402a86b74
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4051780491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4051780491 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (4051780491 : Int) * (84147394179644867409260647303107136826673030436234863118415382938955695379026401851279072339389945220389626849823 : Int) * (((35 * 2 ^ 407 : Nat) : Int) : Int) = (340946770105572023077124003476761260677181433157385637877250871426354930450078025594938828701317910885533385488882618203093 : Int) * 137438953472 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanH0) = N3.frac (340946770105572023077124003476761260677181433157385637877250871426354930450078025594938828701317910885533385488882618203093) (((35 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4051780491 : Int) * (19577214902955421818304616263826605556005181118952615098480123078864692420276719388194875474691000987528901920142481 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (79322577411909236366082390873013949398574000752693756209453806442222815177192784438569452154527362054531339098685744456138171 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanP6) = N3.frac (79322577411909236366082390873013949398574000752693756209453806442222815177192784438569452154527362054531339098685744456138171) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (79322577411909236366082390873013949398574000752693756209453806442222815177192784438569452154527362054531339098685744456138171 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (79322577411909236366082390873013949398574000752693756209453806442222815177192784438569452154527362054531339098685744456138171 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanP6) / (13 : Rat)) = N3.frac (79322577411909236366082390873013949398574000752693756209453806442222815177192784438569452154527362054531339098685744456138171) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((340946770105572023077124003476761260677181433157385637877250871426354930450078025594938828701317910885533385488882618203093 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (79322577411909236366082390873013949398574000752693756209453806442222815177192784438569452154527362054531339098685744456138171 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanH0) - ((q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanP6) / (13 : Rat))) = N3.frac (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((340946770105572023077124003476761260677181433157385637877250871426354930450078025594938828701317910885533385488882618203093 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (79322577411909236366082390873013949398574000752693756209453806442222815177192784438569452154527362054531339098685744456138171 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (83723931178639213800891917405624559596005400096266133389729630592585045833687026626415483418648784049683721082273911795470375205606370214649245841 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanH0) + ((q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanP6) / (13 : Rat))) = N3.frac (83723931178639213800891917405624559596005400096266133389729630592585045833687026626415483418648784049683721082273911795470375205606370214649245841) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32414243929 : Int) * 137438953472 - (4051780491 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G021082P07AtanUp - q11EdgeS000G021082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((83723931178639213800891917405624559596005400096266133389729630592585045833687026626415483418648784049683721082273911795470375205606370214649245841 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 481 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001 : Int) * ((455 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanH0) + ((q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P07AtanUp - q11EdgeS000G021082P07AtanDown)) = N3.frac (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082P07AtanSeries.lo = N3.frac (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_62af0844df8d4272
  have hBridge52 : q11EdgeS000G021082P07AtanSeries.hi = N3.frac (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8e79c3b0147864d9
  have hInt53 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanH0) - ((q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanP6) / (13 : Rat))) = q11EdgeS000G021082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanH0) + ((q11EdgeS000G021082P07AtanDown * q11EdgeS000G021082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P07AtanUp - q11EdgeS000G021082P07AtanDown)) = q11EdgeS000G021082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_74117aaee82ce26f : q11EdgeS000G021082P07AtanShifted.lo = N3.frac (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d53b6da65cafe9df : q11EdgeS000G021082P07AtanShifted.hi = N3.frac (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanShifted_exact : atanS q11EdgeS000G021082P07AtanReduced = q11EdgeS000G021082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082P07AtanReduced q11EdgeS000G021082P07AtanRatio q11EdgeS000G021082P07AtanIndex q11EdgeS000G021082P07AtanSeries q11EdgeS000G021082P07AtanShifted
    q11EdgeS000G021082P07AtanIndex_exact q11EdgeS000G021082P07AtanRatio_exact q11EdgeS000G021082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P07AtanSeries.lo = N3.frac (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_62af0844df8d4272
  have hBridge5 : q11EdgeS000G021082P07AtanSeries.hi = N3.frac (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8e79c3b0147864d9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871 : Int) * 1) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871 : Int) * 1 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082P07AtanSeries.lo) = N3.frac (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001 : Int) * 1) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001 : Int) * 1 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082P07AtanSeries.hi) = N3.frac (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082P07AtanShifted.lo = N3.frac (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_74117aaee82ce26f
  have hBridge17 : q11EdgeS000G021082P07AtanShifted.hi = N3.frac (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d53b6da65cafe9df
  have hInt18 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082P07AtanSeries.lo) = q11EdgeS000G021082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082P07AtanSeries.hi) = q11EdgeS000G021082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7d270d23981d999d : q11EdgeS000G021082P07AtanPositive.lo = N3.frac (83514793792556807271340007657618894783777687114023572801883480238919685280168252718149071915529491378891537287855481669783921578865952220170942299339646930308211) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61e82e0569ab95e5 : q11EdgeS000G021082P07AtanPositive.hi = N3.frac (83514793792606087143233434103418168478231192169925674178862821793928021182639239262504781614294425884980391807589102825305632557905783639645175476893601277883277) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G021082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P07AtanPositive_exact : atanP q11EdgeS000G021082P07AtanMagnitude = q11EdgeS000G021082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082P07AtanMagnitude q11EdgeS000G021082P07AtanReduced q11EdgeS000G021082P07AtanShifted q11EdgeS000G021082P07AtanPositive
    q11EdgeS000G021082P07AtanReduced_exact q11EdgeS000G021082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P07AtanMagnitude = N3.frac (50041139542504047227) (1475241973437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1475241973437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1475241973437499999 rfl
  have hInt7 : (1 : Int) * 1475241973437500000 < (50041139542504047227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48565897569066547226 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082P07AtanShifted.lo = N3.frac (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_74117aaee82ce26f
  have hBridge24 : q11EdgeS000G021082P07AtanShifted.hi = N3.frac (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d53b6da65cafe9df
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 481 : Nat) : Int) - (83723931181222898328661457524374109069357291214476342914047831509991905526086955345881077599222353800267802506728184821492649509979481493875962001 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) = (83514793792556807271340007657618894783777687114023572801883480238919685280168252718149071915529491378891537287855481669783921578865952220170942299339646930308211 : Int) * 100000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P07AtanShifted.hi) = N3.frac (83514793792556807271340007657618894783777687114023572801883480238919685280168252718149071915529491378891537287855481669783921578865952220170942299339646930308211) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 481 : Nat) : Int) - (83723931178639213795339336986790913050379632735155156931829450539896482899025260175459886356245289138983859431456996451653181468698368102719573871 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) = (83514793792606087143233434103418168478231192169925674178862821793928021182639239262504781614294425884980391807589102825305632557905783639645175476893601277883277 : Int) * 200000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P07AtanShifted.lo) = N3.frac (83514793792606087143233434103418168478231192169925674178862821793928021182639239262504781614294425884980391807589102825305632557905783639645175476893601277883277) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082P07AtanPositive.lo = N3.frac (83514793792556807271340007657618894783777687114023572801883480238919685280168252718149071915529491378891537287855481669783921578865952220170942299339646930308211) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7d270d23981d999d
  have hBridge46 : q11EdgeS000G021082P07AtanPositive.hi = N3.frac (83514793792606087143233434103418168478231192169925674178862821793928021182639239262504781614294425884980391807589102825305632557905783639645175476893601277883277) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61e82e0569ab95e5
  have hInt47 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (83514793792556807271340007657618894783777687114023572801883480238919685280168252718149071915529491378891537287855481669783921578865952220170942299339646930308211 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) = (83514793792556807271340007657618894783777687114023572801883480238919685280168252718149071915529491378891537287855481669783921578865952220170942299339646930308211 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P07AtanShifted.hi) = q11EdgeS000G021082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (83514793792606087143233434103418168478231192169925674178862821793928021182639239262504781614294425884980391807589102825305632557905783639645175476893601277883277 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) = (83514793792606087143233434103418168478231192169925674178862821793928021182639239262504781614294425884980391807589102825305632557905783639645175476893601277883277 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P07AtanShifted.lo) = q11EdgeS000G021082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082P07AtanValue_exact : atanI q11EdgeS000G021082P07AtanArgument = q11EdgeS000G021082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082P07AtanArgument q11EdgeS000G021082P07AtanMagnitude q11EdgeS000G021082P07AtanPositive q11EdgeS000G021082P07AtanValue
    q11EdgeS000G021082P07AtanMagnitude_exact q11EdgeS000G021082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P07AtanArgument = N3.frac (50041139542504047227) (1475241973437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1475241973437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1475241973437499999 rfl
  have hInt7 : (0 : Int) * 1475241973437500000 ≤ (50041139542504047227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50041139542504047227 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P07AtanPositive.lo = N3.frac (83514793792556807271340007657618894783777687114023572801883480238919685280168252718149071915529491378891537287855481669783921578865952220170942299339646930308211) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7d270d23981d999d
  have hBridge10 : q11EdgeS000G021082P07AtanPositive.hi = N3.frac (83514793792606087143233434103418168478231192169925674178862821793928021182639239262504781614294425884980391807589102825305632557905783639645175476893601277883277) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61e82e0569ab95e5
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1694703967814 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) ≤ (83514793792556807271340007657618894783777687114023572801883480238919685280168252718149071915529491378891537287855481669783921578865952220170942299339646930308211 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10943577775674802630569745152762680230448482493212147235519822199956074851884743880521045644810248010003701109544208330896666480494518125062646236302705988468736 rfl
  have hInt13 : (83514793792556807271340007657618894783777687114023572801883480238919685280168252718149071915529491378891537287855481669783921578865952220170942299339646930308211 : Int) * 1099511627776 < ((1694703967814 : Int)+1) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43240213972134663360588806618625971392919290750217489667896483976402878286962353789261183850958827264567574741142437688750124174034144358700553763697294011531263 rfl
  have hBridge14 : (rdn q11EdgeS000G021082P07AtanPositive.lo) = N3.frac (1694703967814) 1099511627776 := root129_rdn_cert (1694703967814 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1694703967816 : Int)-1) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) < (83514793792606087143233434103418168478231192169925674178862821793928021182639239262504781614294425884980391807589102825305632557905783639645175476893601277883277 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10943578189999399254296850528484635370646070351309357403997969398453517710177242259482571728828189019000935881444051383945537392708642783032617004155601999101951 rfl
  have hInt17 : (83514793792606087143233434103418168478231192169925674178862821793928021182639239262504781614294425884980391807589102825305632557905783639645175476893601277883277 : Int) * 1099511627776 ≤ (1694703967816 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43240213557810066736861701242904016252721702892120279499418336777905435428669855410299657766940886255570339969242594635701253261820019700730582995844398000898048 rfl
  have hBridge18 : (rup q11EdgeS000G021082P07AtanPositive.hi) = N3.frac (1694703967816) 1099511627776 := root129_rup_cert (1694703967816 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082P07AtanValue.lo = N3.frac (847351983907) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G021082P07AtanValue.hi = N3.frac (211837995977) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694703967814 : Int) * 549755813888 = (847351983907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082P07AtanPositive.lo) = q11EdgeS000G021082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694703967816 : Int) * 137438953472 = (211837995977 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082P07AtanPositive.hi) = q11EdgeS000G021082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082P07 : EV := ⟨⟨((-995161916987 : Rat) / 1099511627776), ((-124395239623 : Rat) / 137438953472)⟩, ⟨((545016813321 : Rat) / 2199023255552), ((545016813323 : Rat) / 2199023255552)⟩, ⟨((847351983907 : Rat) / 549755813888), ((211837995977 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G021082P07AtU_exact : edge q11EdgeS000G021082P07U q11EdgeS000G021082Y = q11EdgeS000G021082P07 := by
  refine q11Edge082_exact q11EdgeS000G021082P07U q11EdgeS000G021082Y q11EdgeS000G021082P07LogArgument q11EdgeS000G021082P07AtanArgument q11EdgeS000G021082P07LogValue q11EdgeS000G021082P07AtanValue q11EdgeS000G021082P07
    q11EdgeS000G021082P07LogArgument_exact q11EdgeS000G021082P07AtanArgument_exact q11EdgeS000G021082P07LogValue_exact q11EdgeS000G021082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P07U = N3.frac (50041139542504047227) (39073124182478005625) := rfl
  have hBridge5 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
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
  have hInt17 : 0 < (39073124182478005625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39073124182478005624 rfl
  have hInt18 : (0 : Int) * 39073124182478005625 ≤ (50041139542504047227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50041139542504047227 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082P07LogValue.lo = N3.frac (545016813321) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G021082P07LogValue.hi = N3.frac (545016813323) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (545016813321 : Int) * (2199023255552 : Int) = (545016813321 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.lo) = N3.frac (545016813321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (545016813323 : Int) * (2199023255552 : Int) = (545016813323 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.hi) = N3.frac (545016813323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082P07AtanValue.lo = N3.frac (847351983907) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G021082P07AtanValue.hi = N3.frac (211837995977) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((545016813321 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654006442231 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654006442231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39073124182478005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85922708744340362444123668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (50041139542504047227 : Int) * (-1654006442231 : Int) * (85922708744340362444123668480000 : Int) = (-82768367179882130158848671243437 : Int) * 39073124182478005625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.lo) - (1 : Rat))) = N3.frac (-82768367179882130158848671243437) (85922708744340362444123668480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (847351983907 : Int) * (1074033859304254530551545856 : Int) = (62502460646757171073515625 : Int) * 62516998691964809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082P07AtanValue.lo) = N3.frac (62502460646757171073515625) (1074033859304254530551545856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85922708744340362444123668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85922708744340362444123668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-82768367179882130158848671243437 : Int) * 1074033859304254530551545856 + (62502460646757171073515625 : Int) * 85922708744340362444123668480000) * (85922708744340362444123668480000 : Int) = (-77768170328141556472967421243437 : Int) * 85922708744340362444123668480000 * 1074033859304254530551545856 := rfl
  have hBridge57 : ((q11EdgeS000G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P07AtanValue.lo)) = N3.frac (-77768170328141556472967421243437) (85922708744340362444123668480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((545016813323 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654006442229 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654006442229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39073124182478005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85922708744340362444123668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (50041139542504047227 : Int) * (-1654006442229 : Int) * (85922708744340362444123668480000 : Int) = (-82768367179782047879763663148983 : Int) * 39073124182478005625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.hi) - (1 : Rat))) = N3.frac (-82768367179782047879763663148983) (85922708744340362444123668480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268508464826063632637886464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (211837995977 : Int) * (268508464826063632637886464 : Int) = (15625615161707733293046875 : Int) * 62516998691964809 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082P07AtanValue.hi) = N3.frac (15625615161707733293046875) (268508464826063632637886464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85922708744340362444123668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268508464826063632637886464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85922708744340362444123668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82768367179782047879763663148983 : Int) * 268508464826063632637886464 + (15625615161707733293046875 : Int) * 85922708744340362444123668480000) * (85922708744340362444123668480000 : Int) = (-77768170328035573225988663148983 : Int) * 85922708744340362444123668480000 * 268508464826063632637886464 := rfl
  have hBridge77 : ((q11EdgeS000G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P07AtanValue.hi)) = N3.frac (-77768170328035573225988663148983) (85922708744340362444123668480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85922708744340362444123668480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-995161916987 : Int) * 85922708744340362444123668480000 ≤ (-77768170328141556472967421243437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77275958149851925467170642853888 rfl
  have hInt80 : (-77768170328141556472967421243437 : Int) * 1099511627776 < ((-995161916987 : Int)+1) * 85922708744340362444123668480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8646750594488436976953025626111 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P07AtanValue.lo))) = N3.frac (-995161916987) 1099511627776 := root129_rdn_cert (-995161916987 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85922708744340362444123668480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-995161916984 : Int)-1) * 85922708744340362444123668480000 < (-77768170328035573225988663148983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21960353063771347106976803848191 rfl
  have hInt84 : (-77768170328035573225988663148983 : Int) * 1099511627776 ≤ (-995161916984 : Int) * 85922708744340362444123668480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63962355680569015337146864631808 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P07AtanValue.hi))) = N3.frac (-995161916984) 1099511627776 := root129_rup_cert (-995161916984 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082P07.g.lo = N3.frac (-995161916987) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-995161916987 : Int) * 1099511627776 = (-995161916987 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P07AtanValue.lo))) = q11EdgeS000G021082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082P07.g.hi = N3.frac (-124395239623) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-995161916984 : Int) * 137438953472 = (-124395239623 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P07AtanValue.hi))) = q11EdgeS000G021082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082P07.l.lo = N3.frac (545016813321) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (545016813321 : Int) * 2199023255552 = (545016813321 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.lo) = q11EdgeS000G021082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082P07.l.hi = N3.frac (545016813323) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (545016813323 : Int) * 2199023255552 = (545016813323 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P07LogValue.hi) = q11EdgeS000G021082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082P07.a.lo = N3.frac (847351983907) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (847351983907 : Int) * 549755813888 = (847351983907 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G021082P07AtanValue.lo = q11EdgeS000G021082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082P07.a.hi = N3.frac (211837995977) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (211837995977 : Int) * 137438953472 = (211837995977 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G021082P07AtanValue.hi = q11EdgeS000G021082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082P07_exact : edge (q11EdgeS000G021082X - pinnedEdge 7) q11EdgeS000G021082Y = q11EdgeS000G021082P07 := by
  rw [q11EdgeS000G021082P07U_exact]
  exact q11EdgeS000G021082P07AtU_exact

end Li2Lean.P0.Q11Data
end
