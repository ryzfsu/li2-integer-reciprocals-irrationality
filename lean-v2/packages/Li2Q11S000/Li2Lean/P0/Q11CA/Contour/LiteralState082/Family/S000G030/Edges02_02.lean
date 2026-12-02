/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G030.Coordinates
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
def q11EdgeS000G030082P02U : Rat := ((15248352426543908549 : Rat) / 8004379534691005000)
def q11EdgeS000G030082P02LogArgument : Rat := ((232695985467072298525628416257675285401 : Rat) / 64070091735380189716260827910025000000)
def q11EdgeS000G030082P02AtanArgument : Rat := ((15248352426543908549 : Rat) / 428641742000000000)
theorem q11EdgeS000G030082P02U_exact : q11EdgeS000G030082X - pinnedEdge 2 = q11EdgeS000G030082P02U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 32 - (16 : Int) * 8004379534691005000) * (8004379534691005000 : Int) = (15248352426543908549 : Int) * 8004379534691005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G030082X - pinnedEdge 2) = N3.frac (15248352426543908549) (8004379534691005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082P02U = N3.frac (15248352426543908549) (8004379534691005000) := rfl
  have hInt9 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15248352426543908549 : Int) * 8004379534691005000 = (15248352426543908549 : Int) * 8004379534691005000 := rfl
  have hBridge12 : (q11EdgeS000G030082X - pinnedEdge 2) = q11EdgeS000G030082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082P02LogArgument_exact : q11EdgeS000G030082P02U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082P02LogArgument := by
  have hBridge1 : q11EdgeS000G030082P02U = N3.frac (15248352426543908549) (8004379534691005000) := rfl
  have hInt2 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15248352426543908549 : Int) * (15248352426543908549 : Int) * (64070091735380189716260827910025000000 : Int) = (232512251724087503961628416257675285401 : Int) * 8004379534691005000 * 8004379534691005000 := rfl
  have hBridge6 : (q11EdgeS000G030082P02U * q11EdgeS000G030082P02U) = N3.frac (232512251724087503961628416257675285401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02U ^ 2) = (q11EdgeS000G030082P02U * q11EdgeS000G030082P02U) := pow_two q11EdgeS000G030082P02U
  have hBridge8 : (q11EdgeS000G030082P02U ^ 2) = N3.frac (232512251724087503961628416257675285401) (64070091735380189716260827910025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt10 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85728348400000 : Int) * (85728348400000 : Int) * (2562803669415207588650433116401 : Int) = (7349349719391782560000000000 : Int) * 1600875906938201 * 1600875906938201 := rfl
  have hBridge14 : (q11EdgeS000G030082Y * q11EdgeS000G030082Y) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G030082Y ^ 2) = (q11EdgeS000G030082Y * q11EdgeS000G030082Y) := pow_two q11EdgeS000G030082Y
  have hBridge16 : (q11EdgeS000G030082Y ^ 2) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := hBridge15.trans hBridge14
  have hInt17 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((232512251724087503961628416257675285401 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 64070091735380189716260827910025000000) * (64070091735380189716260827910025000000 : Int) = (232695985467072298525628416257675285401 : Int) * 64070091735380189716260827910025000000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082P02U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (232695985467072298525628416257675285401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082P02LogArgument = N3.frac (232695985467072298525628416257675285401) (64070091735380189716260827910025000000) := rfl
  have hInt23 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232695985467072298525628416257675285401 : Int) * 64070091735380189716260827910025000000 = (232695985467072298525628416257675285401 : Int) * 64070091735380189716260827910025000000 := rfl
  have hBridge26 : ((q11EdgeS000G030082P02U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082P02AtanArgument_exact : q11EdgeS000G030082P02U / q11EdgeS000G030082Y = q11EdgeS000G030082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G030082P02U = N3.frac (15248352426543908549) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15248352426543908549 : Int) * 1600875906938201 * (428641742000000000 : Int) = (15248352426543908549 : Int) * 8004379534691005000 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082P02U / q11EdgeS000G030082Y) = N3.frac (15248352426543908549) (428641742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082P02AtanArgument = N3.frac (15248352426543908549) (428641742000000000) := rfl
  have hInt10 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15248352426543908549 : Int) * 428641742000000000 = (15248352426543908549 : Int) * 428641742000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082P02U / q11EdgeS000G030082Y) = q11EdgeS000G030082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082P02LogK : Int := 2
def q11EdgeS000G030082P02LogDown : Rat := ((998328294949 : Rat) / 1099511627776)
def q11EdgeS000G030082P02LogUp : Rat := ((499164147475 : Rat) / 549755813888)
def q11EdgeS000G030082P02LogY : Rat := ((-101183332827 : Rat) / 2097839922725)
theorem q11EdgeS000G030082P02LogK_exact : logRed q11EdgeS000G030082P02LogArgument = q11EdgeS000G030082P02LogK := by
  have hBridge1 : q11EdgeS000G030082P02LogArgument = N3.frac (232695985467072298525628416257675285401) (64070091735380189716260827910025000000) := rfl
  have hInt2 : (64070091735380189716260827910025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14368074899914711855045356747686125399 : Int) * 232695985467072298525628416257675285401 + (52183370704526438260621321811210371008 : Int) * 64070091735380189716260827910025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082P02LogArgument.num = (232695985467072298525628416257675285401 : Int) ∧ q11EdgeS000G030082P02LogArgument.den = (64070091735380189716260827910025000000 : Nat) := N3.canonical hInt2 (-14368074899914711855045356747686125399) (52183370704526438260621321811210371008) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 232695985467072298525628416257675285401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (232695985467072298525628416257675285401 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 232695985467072298525628416257675285401 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64070091735380189716260827910025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64070091735380189716260827910025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64070091735380189716260827910025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (256280366941520758865043311640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232695985467072298525628416257675285401 : Int) * 1 * (256280366941520758865043311640100000000 : Int) = (232695985467072298525628416257675285401 : Int) * 64070091735380189716260827910025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082P02LogArgument / pow2z (2 : Int)) = N3.frac (232695985467072298525628416257675285401) (256280366941520758865043311640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (256280366941520758865043311640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256280366941520758865043311640099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (232695985467072298525628416257675285401 : Int) * 3 ≤ (4 : Int) * 256280366941520758865043311640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327033511364866139883287997787374143797 rfl
  have hBridge42 : (q11EdgeS000G030082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (256280366941520758865043311640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256280366941520758865043311640099999999 rfl
  have hInt45 : (2 : Int) * 256280366941520758865043311640100000000 ≤ (232695985467072298525628416257675285401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185527222518175377846798625492825856203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G030082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 232695985467072298525628416257675285401 : Int) - (Nat.log2 64070091735380189716260827910025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G030082P02LogDown_exact : rdn (q11EdgeS000G030082P02LogArgument / pow2z q11EdgeS000G030082P02LogK) = q11EdgeS000G030082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G030082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P02LogArgument = N3.frac (232695985467072298525628416257675285401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (256280366941520758865043311640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232695985467072298525628416257675285401 : Int) * 1 * (256280366941520758865043311640100000000 : Int) = (232695985467072298525628416257675285401 : Int) * 64070091735380189716260827910025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P02LogArgument / pow2z q11EdgeS000G030082P02LogK) = N3.frac (232695985467072298525628416257675285401) (256280366941520758865043311640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (256280366941520758865043311640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998328294949 : Int) * 256280366941520758865043311640100000000 ≤ (232695985467072298525628416257675285401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208617410164239104099977569043978898176 rfl
  have hInt18 : (232695985467072298525628416257675285401 : Int) * 1099511627776 < ((998328294949 : Int)+1) * 256280366941520758865043311640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47662956777281654765065742596121101823 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082P02LogArgument / pow2z q11EdgeS000G030082P02LogK)) = N3.frac (998328294949) 1099511627776 := root129_rdn_cert (998328294949 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P02LogDown = N3.frac (998328294949) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998328294949 : Int) * 1099511627776 = (998328294949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082P02LogArgument / pow2z q11EdgeS000G030082P02LogK)) = q11EdgeS000G030082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P02LogUp_exact : rup (q11EdgeS000G030082P02LogArgument / pow2z q11EdgeS000G030082P02LogK) = q11EdgeS000G030082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G030082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P02LogArgument = N3.frac (232695985467072298525628416257675285401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (256280366941520758865043311640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232695985467072298525628416257675285401 : Int) * 1 * (256280366941520758865043311640100000000 : Int) = (232695985467072298525628416257675285401 : Int) * 64070091735380189716260827910025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P02LogArgument / pow2z q11EdgeS000G030082P02LogK) = N3.frac (232695985467072298525628416257675285401) (256280366941520758865043311640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (256280366941520758865043311640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998328294950 : Int)-1) * 256280366941520758865043311640100000000 < (232695985467072298525628416257675285401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208617410164239104099977569043978898175 rfl
  have hInt18 : (232695985467072298525628416257675285401 : Int) * 1099511627776 ≤ (998328294950 : Int) * 256280366941520758865043311640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47662956777281654765065742596121101824 rfl
  have hBridge19 : (rup (q11EdgeS000G030082P02LogArgument / pow2z q11EdgeS000G030082P02LogK)) = N3.frac (998328294950) 1099511627776 := root129_rup_cert (998328294950 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P02LogUp = N3.frac (499164147475) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998328294950 : Int) * 549755813888 = (499164147475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082P02LogArgument / pow2z q11EdgeS000G030082P02LogK)) = q11EdgeS000G030082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P02LogY_exact : logCoordinate q11EdgeS000G030082P02LogDown = q11EdgeS000G030082P02LogY := by
  have hBridge1 : q11EdgeS000G030082P02LogDown = N3.frac (998328294949) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998328294949 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-101183332827 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082P02LogDown - (1 : Rat)) = N3.frac (-101183332827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998328294949 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2097839922725 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082P02LogDown + (1 : Rat)) = N3.frac (2097839922725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101183332827 : Int) * 1099511627776 * (2097839922725 : Int) = (-101183332827 : Int) * 1099511627776 * (2097839922725 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082P02LogDown - (1 : Rat)) / (q11EdgeS000G030082P02LogDown + (1 : Rat))) = N3.frac (-101183332827) (2097839922725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082P02LogDown = ((q11EdgeS000G030082P02LogDown - (1 : Rat)) / (q11EdgeS000G030082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082P02LogDown = N3.frac (-101183332827) (2097839922725) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt23 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101183332827 : Int) * 2097839922725 = (-101183332827 : Int) * 2097839922725 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082P02LogDown = q11EdgeS000G030082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082P02LogH0 : Rat := ((127218800637568396180542277570690366526551535527934869534548445878129973551516892388146443706269076702237099775003785140372668 : Rat) / 127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125)
def q11EdgeS000G030082P02LogH1 : Rat := ((28925193165690959122203157282872062251427084302398458948642715747070979365155334600961015510384692301 : Rat) / 86654425532971409296057017664537628140149813930324697680789022840214979370622444015329795989990234375)
def q11EdgeS000G030082P02LogH2 : Rat := ((1314852869648494350158209926453432298718797114612919775026171344228201697248 : Rat) / 6563338463399488601556792681837582202371193095817218094987874827430908203125)
def q11EdgeS000G030082P02LogH3 : Rat := ((213436481937848118424848806256095335884891511577287 : Rat) / 1491351821451352293862392121249041816942607811328125)
def q11EdgeS000G030082P02LogH4 : Rat := ((48502398356744988787989236 : Rat) / 435692301796504563171136875)
def q11EdgeS000G030082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P02LogP1 : Rat := ((10238066841979455811929 : Rat) / 4400932341378833971425625)
def q11EdgeS000G030082P02LogP2 : Rat := ((104818012660839187422629387980099496618701041 : Rat) / 19368205473394185634576521055182361258994906640625)
def q11EdgeS000G030082P02LogP3 : Rat := ((1073133819865120475680512638130712696284819454109155499237972518089 : Rat) / 85238161862331020799438865997890677952872637608015819415426945810791015625)
def q11EdgeS000G030082P02LogP4 : Rat := ((10986815778167844191379264155102541084314576913557742731522744660414907300341650134483681 : Rat) / 375127383259616490459121288591071983290691835196210812470948150823441469136893697036059722900390625)
def q11EdgeS000G030082P02LogP5 : Rat := ((112483754317396917916734236185842150465571780677628063175730595300231775867613908628951965493288086815055630649 : Rat) / 1650910233124059208509207848919629814802273594813079693410040658489922179614607385898481734874259237916190662479400634765625)
def q11EdgeS000G030082P02LogP6 : Rat := ((1151616195338304841672683739911629932861218835479836377935337072116154300552316989278776219790672336240119225789213562187619432211921 : Rat) / 7265544237668942516008626972173528661803489397031169598215314189859540021273977198672245703110233555679803035216890361834238716464102268218994140625)
theorem q11EdgeS000G030082P02LogH6_exact : hsum (q11EdgeS000G030082P02LogY ^ 2) 6 0 = q11EdgeS000G030082P02LogH6 := by
  have hBridge1 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt2 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge6 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge8 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082P02LogH5_exact : hsum (q11EdgeS000G030082P02LogY ^ 2) 5 1 = q11EdgeS000G030082P02LogH5 := by
  have hBridge1 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt2 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge6 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge8 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10238066841979455811929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4400932341378833971425625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH6)) = q11EdgeS000G030082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P02LogY ^ 2) 5 0 q11EdgeS000G030082P02LogH6 q11EdgeS000G030082P02LogH5 q11EdgeS000G030082P02LogH6_exact hBridge32
theorem q11EdgeS000G030082P02LogH4_exact : hsum (q11EdgeS000G030082P02LogY ^ 2) 4 2 = q11EdgeS000G030082P02LogH4 := by
  have hBridge1 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt2 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge6 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge8 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P02LogH4 = N3.frac (48502398356744988787989236) (435692301796504563171136875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48410255755167173685681875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10238066841979455811929 : Int) * (1 : Int) * (48410255755167173685681875 : Int) = (10238066841979455811929 : Int) * 4400932341378833971425625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH5) = N3.frac (10238066841979455811929) (48410255755167173685681875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48410255755167173685681875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435692301796504563171136875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48410255755167173685681875 + (10238066841979455811929 : Int) * 9) * (435692301796504563171136875 : Int) = (48502398356744988787989236 : Int) * 9 * 48410255755167173685681875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH5)) = N3.frac (48502398356744988787989236) (435692301796504563171136875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435692301796504563171136875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435692301796504563171136875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48502398356744988787989236 : Int) * 435692301796504563171136875 = (48502398356744988787989236 : Int) * 435692301796504563171136875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH5)) = q11EdgeS000G030082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P02LogY ^ 2) 4 1 q11EdgeS000G030082P02LogH5 q11EdgeS000G030082P02LogH4 q11EdgeS000G030082P02LogH5_exact hBridge32
theorem q11EdgeS000G030082P02LogH3_exact : hsum (q11EdgeS000G030082P02LogY ^ 2) 3 3 = q11EdgeS000G030082P02LogH3 := by
  have hBridge1 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt2 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge6 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge8 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P02LogH3 = N3.frac (213436481937848118424848806256095335884891511577287) (1491351821451352293862392121249041816942607811328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P02LogH4 = N3.frac (48502398356744988787989236) (435692301796504563171136875) := rfl
  have hInt19 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435692301796504563171136875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213050260207336041980341731607005973848943973046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10238066841979455811929 : Int) * (48502398356744988787989236 : Int) * (213050260207336041980341731607005973848943973046875 : Int) = (55174532930296634929582092727051719421076932916 : Int) * 4400932341378833971425625 * 435692301796504563171136875 := rfl
  have hBridge23 : ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH4) = N3.frac (55174532930296634929582092727051719421076932916) (213050260207336041980341731607005973848943973046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213050260207336041980341731607005973848943973046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1491351821451352293862392121249041816942607811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213050260207336041980341731607005973848943973046875 + (55174532930296634929582092727051719421076932916 : Int) * 7) * (1491351821451352293862392121249041816942607811328125 : Int) = (213436481937848118424848806256095335884891511577287 : Int) * 7 * 213050260207336041980341731607005973848943973046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH4)) = N3.frac (213436481937848118424848806256095335884891511577287) (1491351821451352293862392121249041816942607811328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1491351821451352293862392121249041816942607811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1491351821451352293862392121249041816942607811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213436481937848118424848806256095335884891511577287 : Int) * 1491351821451352293862392121249041816942607811328125 = (213436481937848118424848806256095335884891511577287 : Int) * 1491351821451352293862392121249041816942607811328125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH4)) = q11EdgeS000G030082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P02LogY ^ 2) 3 2 q11EdgeS000G030082P02LogH4 q11EdgeS000G030082P02LogH3 q11EdgeS000G030082P02LogH4_exact hBridge32
theorem q11EdgeS000G030082P02LogH2_exact : hsum (q11EdgeS000G030082P02LogY ^ 2) 2 4 = q11EdgeS000G030082P02LogH2 := by
  have hBridge1 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt2 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge6 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge8 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P02LogH2 = N3.frac (1314852869648494350158209926453432298718797114612919775026171344228201697248) (6563338463399488601556792681837582202371193095817218094987874827430908203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P02LogH3 = N3.frac (213436481937848118424848806256095335884891511577287) (1491351821451352293862392121249041816942607811328125) := rfl
  have hInt19 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1491351821451352293862392121249041816942607811328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6563338463399488601556792681837582202371193095817218094987874827430908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10238066841979455811929 : Int) * (213436481937848118424848806256095335884891511577287 : Int) * (6563338463399488601556792681837582202371193095817218094987874827430908203125 : Int) = (2185176968596629846851390085915858244558495449476156028596378742020056623 : Int) * 4400932341378833971425625 * 1491351821451352293862392121249041816942607811328125 := rfl
  have hBridge23 : ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH3) = N3.frac (2185176968596629846851390085915858244558495449476156028596378742020056623) (6563338463399488601556792681837582202371193095817218094987874827430908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6563338463399488601556792681837582202371193095817218094987874827430908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6563338463399488601556792681837582202371193095817218094987874827430908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6563338463399488601556792681837582202371193095817218094987874827430908203125 + (2185176968596629846851390085915858244558495449476156028596378742020056623 : Int) * 5) * (6563338463399488601556792681837582202371193095817218094987874827430908203125 : Int) = (1314852869648494350158209926453432298718797114612919775026171344228201697248 : Int) * 5 * 6563338463399488601556792681837582202371193095817218094987874827430908203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH3)) = N3.frac (1314852869648494350158209926453432298718797114612919775026171344228201697248) (6563338463399488601556792681837582202371193095817218094987874827430908203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6563338463399488601556792681837582202371193095817218094987874827430908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6563338463399488601556792681837582202371193095817218094987874827430908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1314852869648494350158209926453432298718797114612919775026171344228201697248 : Int) * 6563338463399488601556792681837582202371193095817218094987874827430908203125 = (1314852869648494350158209926453432298718797114612919775026171344228201697248 : Int) * 6563338463399488601556792681837582202371193095817218094987874827430908203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH3)) = q11EdgeS000G030082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P02LogY ^ 2) 2 3 q11EdgeS000G030082P02LogH3 q11EdgeS000G030082P02LogH2 q11EdgeS000G030082P02LogH3_exact hBridge32
theorem q11EdgeS000G030082P02LogH1_exact : hsum (q11EdgeS000G030082P02LogY ^ 2) 1 5 = q11EdgeS000G030082P02LogH1 := by
  have hBridge1 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt2 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge6 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge8 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P02LogH1 = N3.frac (28925193165690959122203157282872062251427084302398458948642715747070979365155334600961015510384692301) (86654425532971409296057017664537628140149813930324697680789022840214979370622444015329795989990234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P02LogH2 = N3.frac (1314852869648494350158209926453432298718797114612919775026171344228201697248) (6563338463399488601556792681837582202371193095817218094987874827430908203125) := rfl
  have hInt19 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6563338463399488601556792681837582202371193095817218094987874827430908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28884808510990469765352339221512542713383271310108232560263007613404993123540814671776598663330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10238066841979455811929 : Int) * (1314852869648494350158209926453432298718797114612919775026171344228201697248 : Int) * (28884808510990469765352339221512542713383271310108232560263007613404993123540814671776598663330078125 : Int) = (13461551566829785616939353786506512681270997430075462793236044555328747204839976394805615684871392 : Int) * 4400932341378833971425625 * 6563338463399488601556792681837582202371193095817218094987874827430908203125 := rfl
  have hBridge23 : ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH2) = N3.frac (13461551566829785616939353786506512681270997430075462793236044555328747204839976394805615684871392) (28884808510990469765352339221512542713383271310108232560263007613404993123540814671776598663330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28884808510990469765352339221512542713383271310108232560263007613404993123540814671776598663330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86654425532971409296057017664537628140149813930324697680789022840214979370622444015329795989990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28884808510990469765352339221512542713383271310108232560263007613404993123540814671776598663330078125 + (13461551566829785616939353786506512681270997430075462793236044555328747204839976394805615684871392 : Int) * 3) * (86654425532971409296057017664537628140149813930324697680789022840214979370622444015329795989990234375 : Int) = (28925193165690959122203157282872062251427084302398458948642715747070979365155334600961015510384692301 : Int) * 3 * 28884808510990469765352339221512542713383271310108232560263007613404993123540814671776598663330078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH2)) = N3.frac (28925193165690959122203157282872062251427084302398458948642715747070979365155334600961015510384692301) (86654425532971409296057017664537628140149813930324697680789022840214979370622444015329795989990234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86654425532971409296057017664537628140149813930324697680789022840214979370622444015329795989990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86654425532971409296057017664537628140149813930324697680789022840214979370622444015329795989990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28925193165690959122203157282872062251427084302398458948642715747070979365155334600961015510384692301 : Int) * 86654425532971409296057017664537628140149813930324697680789022840214979370622444015329795989990234375 = (28925193165690959122203157282872062251427084302398458948642715747070979365155334600961015510384692301 : Int) * 86654425532971409296057017664537628140149813930324697680789022840214979370622444015329795989990234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH2)) = q11EdgeS000G030082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P02LogY ^ 2) 1 4 q11EdgeS000G030082P02LogH2 q11EdgeS000G030082P02LogH1 q11EdgeS000G030082P02LogH2_exact hBridge32
theorem q11EdgeS000G030082P02LogH0_exact : hsum (q11EdgeS000G030082P02LogY ^ 2) 0 6 = q11EdgeS000G030082P02LogH0 := by
  have hBridge1 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt2 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge6 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge8 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P02LogH0 = N3.frac (127218800637568396180542277570690366526551535527934869534548445878129973551516892388146443706269076702237099775003785140372668) (127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P02LogH1 = N3.frac (28925193165690959122203157282872062251427084302398458948642715747070979365155334600961015510384692301) (86654425532971409296057017664537628140149813930324697680789022840214979370622444015329795989990234375) := rfl
  have hInt19 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86654425532971409296057017664537628140149813930324697680789022840214979370622444015329795989990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10238066841979455811929 : Int) * (28925193165690959122203157282872062251427084302398458948642715747070979365155334600961015510384692301 : Int) * (127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 : Int) = (98712687015837125333273203878870786776468727327733141975315174405965721192123673963350120951115382690418764089936263419543 : Int) * 4400932341378833971425625 * 86654425532971409296057017664537628140149813930324697680789022840214979370622444015329795989990234375 := rfl
  have hBridge23 : ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH1) = N3.frac (98712687015837125333273203878870786776468727327733141975315174405965721192123673963350120951115382690418764089936263419543) (127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 + (98712687015837125333273203878870786776468727327733141975315174405965721192123673963350120951115382690418764089936263419543 : Int) * 1) * (127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 : Int) = (127218800637568396180542277570690366526551535527934869534548445878129973551516892388146443706269076702237099775003785140372668 : Int) * 1 * 127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH1)) = N3.frac (127218800637568396180542277570690366526551535527934869534548445878129973551516892388146443706269076702237099775003785140372668) (127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127218800637568396180542277570690366526551535527934869534548445878129973551516892388146443706269076702237099775003785140372668 : Int) * 127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 = (127218800637568396180542277570690366526551535527934869534548445878129973551516892388146443706269076702237099775003785140372668 : Int) * 127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P02LogY ^ 2) * q11EdgeS000G030082P02LogH1)) = q11EdgeS000G030082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P02LogY ^ 2) 0 5 q11EdgeS000G030082P02LogH1 q11EdgeS000G030082P02LogH0 q11EdgeS000G030082P02LogH1_exact hBridge32
theorem q11EdgeS000G030082P02LogP0_exact : (q11EdgeS000G030082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P02LogP0 := by
  have hBridge1 : q11EdgeS000G030082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082P02LogP1_exact : (q11EdgeS000G030082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P02LogP1 := by
  have hBridge1 : q11EdgeS000G030082P02LogP1 = N3.frac (10238066841979455811929) (4400932341378833971425625) := rfl
  have hBridge2 : q11EdgeS000G030082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt4 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge8 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge10 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10238066841979455811929 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 1 * 4400932341378833971425625 := rfl
  have hBridge15 : (q11EdgeS000G030082P02LogP0 * (q11EdgeS000G030082P02LogY ^ 2)) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10238066841979455811929 : Int) * 4400932341378833971425625 = (10238066841979455811929 : Int) * 4400932341378833971425625 := rfl
  have hBridge19 : (q11EdgeS000G030082P02LogP0 * (q11EdgeS000G030082P02LogY ^ 2)) = q11EdgeS000G030082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P02LogY ^ 2) 0 q11EdgeS000G030082P02LogP0 q11EdgeS000G030082P02LogP1 q11EdgeS000G030082P02LogP0_exact hBridge19
theorem q11EdgeS000G030082P02LogP2_exact : (q11EdgeS000G030082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P02LogP2 := by
  have hBridge1 : q11EdgeS000G030082P02LogP2 = N3.frac (104818012660839187422629387980099496618701041) (19368205473394185634576521055182361258994906640625) := rfl
  have hBridge2 : q11EdgeS000G030082P02LogP1 = N3.frac (10238066841979455811929) (4400932341378833971425625) := rfl
  have hBridge3 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt4 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge8 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge10 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge9.trans hBridge8
  have hInt11 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19368205473394185634576521055182361258994906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10238066841979455811929 : Int) * (10238066841979455811929 : Int) * (19368205473394185634576521055182361258994906640625 : Int) = (104818012660839187422629387980099496618701041 : Int) * 4400932341378833971425625 * 4400932341378833971425625 := rfl
  have hBridge15 : (q11EdgeS000G030082P02LogP1 * (q11EdgeS000G030082P02LogY ^ 2)) = N3.frac (104818012660839187422629387980099496618701041) (19368205473394185634576521055182361258994906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19368205473394185634576521055182361258994906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19368205473394185634576521055182361258994906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104818012660839187422629387980099496618701041 : Int) * 19368205473394185634576521055182361258994906640625 = (104818012660839187422629387980099496618701041 : Int) * 19368205473394185634576521055182361258994906640625 := rfl
  have hBridge19 : (q11EdgeS000G030082P02LogP1 * (q11EdgeS000G030082P02LogY ^ 2)) = q11EdgeS000G030082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P02LogY ^ 2) 1 q11EdgeS000G030082P02LogP1 q11EdgeS000G030082P02LogP2 q11EdgeS000G030082P02LogP1_exact hBridge19
theorem q11EdgeS000G030082P02LogP3_exact : (q11EdgeS000G030082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P02LogP3 := by
  have hBridge1 : q11EdgeS000G030082P02LogP3 = N3.frac (1073133819865120475680512638130712696284819454109155499237972518089) (85238161862331020799438865997890677952872637608015819415426945810791015625) := rfl
  have hBridge2 : q11EdgeS000G030082P02LogP2 = N3.frac (104818012660839187422629387980099496618701041) (19368205473394185634576521055182361258994906640625) := rfl
  have hBridge3 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt4 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge8 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge10 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge9.trans hBridge8
  have hInt11 : (19368205473394185634576521055182361258994906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85238161862331020799438865997890677952872637608015819415426945810791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104818012660839187422629387980099496618701041 : Int) * (10238066841979455811929 : Int) * (85238161862331020799438865997890677952872637608015819415426945810791015625 : Int) = (1073133819865120475680512638130712696284819454109155499237972518089 : Int) * 19368205473394185634576521055182361258994906640625 * 4400932341378833971425625 := rfl
  have hBridge15 : (q11EdgeS000G030082P02LogP2 * (q11EdgeS000G030082P02LogY ^ 2)) = N3.frac (1073133819865120475680512638130712696284819454109155499237972518089) (85238161862331020799438865997890677952872637608015819415426945810791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85238161862331020799438865997890677952872637608015819415426945810791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85238161862331020799438865997890677952872637608015819415426945810791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1073133819865120475680512638130712696284819454109155499237972518089 : Int) * 85238161862331020799438865997890677952872637608015819415426945810791015625 = (1073133819865120475680512638130712696284819454109155499237972518089 : Int) * 85238161862331020799438865997890677952872637608015819415426945810791015625 := rfl
  have hBridge19 : (q11EdgeS000G030082P02LogP2 * (q11EdgeS000G030082P02LogY ^ 2)) = q11EdgeS000G030082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P02LogY ^ 2) 2 q11EdgeS000G030082P02LogP2 q11EdgeS000G030082P02LogP3 q11EdgeS000G030082P02LogP2_exact hBridge19
theorem q11EdgeS000G030082P02LogP4_exact : (q11EdgeS000G030082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P02LogP4 := by
  have hBridge1 : q11EdgeS000G030082P02LogP4 = N3.frac (10986815778167844191379264155102541084314576913557742731522744660414907300341650134483681) (375127383259616490459121288591071983290691835196210812470948150823441469136893697036059722900390625) := rfl
  have hBridge2 : q11EdgeS000G030082P02LogP3 = N3.frac (1073133819865120475680512638130712696284819454109155499237972518089) (85238161862331020799438865997890677952872637608015819415426945810791015625) := rfl
  have hBridge3 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt4 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge8 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge10 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge9.trans hBridge8
  have hInt11 : (85238161862331020799438865997890677952872637608015819415426945810791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375127383259616490459121288591071983290691835196210812470948150823441469136893697036059722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1073133819865120475680512638130712696284819454109155499237972518089 : Int) * (10238066841979455811929 : Int) * (375127383259616490459121288591071983290691835196210812470948150823441469136893697036059722900390625 : Int) = (10986815778167844191379264155102541084314576913557742731522744660414907300341650134483681 : Int) * 85238161862331020799438865997890677952872637608015819415426945810791015625 * 4400932341378833971425625 := rfl
  have hBridge15 : (q11EdgeS000G030082P02LogP3 * (q11EdgeS000G030082P02LogY ^ 2)) = N3.frac (10986815778167844191379264155102541084314576913557742731522744660414907300341650134483681) (375127383259616490459121288591071983290691835196210812470948150823441469136893697036059722900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375127383259616490459121288591071983290691835196210812470948150823441469136893697036059722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375127383259616490459121288591071983290691835196210812470948150823441469136893697036059722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10986815778167844191379264155102541084314576913557742731522744660414907300341650134483681 : Int) * 375127383259616490459121288591071983290691835196210812470948150823441469136893697036059722900390625 = (10986815778167844191379264155102541084314576913557742731522744660414907300341650134483681 : Int) * 375127383259616490459121288591071983290691835196210812470948150823441469136893697036059722900390625 := rfl
  have hBridge19 : (q11EdgeS000G030082P02LogP3 * (q11EdgeS000G030082P02LogY ^ 2)) = q11EdgeS000G030082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P02LogY ^ 2) 3 q11EdgeS000G030082P02LogP3 q11EdgeS000G030082P02LogP4 q11EdgeS000G030082P02LogP3_exact hBridge19
theorem q11EdgeS000G030082P02LogP5_exact : (q11EdgeS000G030082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P02LogP5 := by
  have hBridge1 : q11EdgeS000G030082P02LogP5 = N3.frac (112483754317396917916734236185842150465571780677628063175730595300231775867613908628951965493288086815055630649) (1650910233124059208509207848919629814802273594813079693410040658489922179614607385898481734874259237916190662479400634765625) := rfl
  have hBridge2 : q11EdgeS000G030082P02LogP4 = N3.frac (10986815778167844191379264155102541084314576913557742731522744660414907300341650134483681) (375127383259616490459121288591071983290691835196210812470948150823441469136893697036059722900390625) := rfl
  have hBridge3 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt4 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge8 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge10 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge9.trans hBridge8
  have hInt11 : (375127383259616490459121288591071983290691835196210812470948150823441469136893697036059722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1650910233124059208509207848919629814802273594813079693410040658489922179614607385898481734874259237916190662479400634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10986815778167844191379264155102541084314576913557742731522744660414907300341650134483681 : Int) * (10238066841979455811929 : Int) * (1650910233124059208509207848919629814802273594813079693410040658489922179614607385898481734874259237916190662479400634765625 : Int) = (112483754317396917916734236185842150465571780677628063175730595300231775867613908628951965493288086815055630649 : Int) * 375127383259616490459121288591071983290691835196210812470948150823441469136893697036059722900390625 * 4400932341378833971425625 := rfl
  have hBridge15 : (q11EdgeS000G030082P02LogP4 * (q11EdgeS000G030082P02LogY ^ 2)) = N3.frac (112483754317396917916734236185842150465571780677628063175730595300231775867613908628951965493288086815055630649) (1650910233124059208509207848919629814802273594813079693410040658489922179614607385898481734874259237916190662479400634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1650910233124059208509207848919629814802273594813079693410040658489922179614607385898481734874259237916190662479400634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1650910233124059208509207848919629814802273594813079693410040658489922179614607385898481734874259237916190662479400634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112483754317396917916734236185842150465571780677628063175730595300231775867613908628951965493288086815055630649 : Int) * 1650910233124059208509207848919629814802273594813079693410040658489922179614607385898481734874259237916190662479400634765625 = (112483754317396917916734236185842150465571780677628063175730595300231775867613908628951965493288086815055630649 : Int) * 1650910233124059208509207848919629814802273594813079693410040658489922179614607385898481734874259237916190662479400634765625 := rfl
  have hBridge19 : (q11EdgeS000G030082P02LogP4 * (q11EdgeS000G030082P02LogY ^ 2)) = q11EdgeS000G030082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P02LogY ^ 2) 4 q11EdgeS000G030082P02LogP4 q11EdgeS000G030082P02LogP5 q11EdgeS000G030082P02LogP4_exact hBridge19
theorem q11EdgeS000G030082P02LogP6_exact : (q11EdgeS000G030082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P02LogP6 := by
  have hBridge1 : q11EdgeS000G030082P02LogP6 = N3.frac (1151616195338304841672683739911629932861218835479836377935337072116154300552316989278776219790672336240119225789213562187619432211921) (7265544237668942516008626972173528661803489397031169598215314189859540021273977198672245703110233555679803035216890361834238716464102268218994140625) := rfl
  have hBridge2 : q11EdgeS000G030082P02LogP5 = N3.frac (112483754317396917916734236185842150465571780677628063175730595300231775867613908628951965493288086815055630649) (1650910233124059208509207848919629814802273594813079693410040658489922179614607385898481734874259237916190662479400634765625) := rfl
  have hBridge3 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hInt4 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge8 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge10 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge9.trans hBridge8
  have hInt11 : (1650910233124059208509207848919629814802273594813079693410040658489922179614607385898481734874259237916190662479400634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7265544237668942516008626972173528661803489397031169598215314189859540021273977198672245703110233555679803035216890361834238716464102268218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112483754317396917916734236185842150465571780677628063175730595300231775867613908628951965493288086815055630649 : Int) * (10238066841979455811929 : Int) * (7265544237668942516008626972173528661803489397031169598215314189859540021273977198672245703110233555679803035216890361834238716464102268218994140625 : Int) = (1151616195338304841672683739911629932861218835479836377935337072116154300552316989278776219790672336240119225789213562187619432211921 : Int) * 1650910233124059208509207848919629814802273594813079693410040658489922179614607385898481734874259237916190662479400634765625 * 4400932341378833971425625 := rfl
  have hBridge15 : (q11EdgeS000G030082P02LogP5 * (q11EdgeS000G030082P02LogY ^ 2)) = N3.frac (1151616195338304841672683739911629932861218835479836377935337072116154300552316989278776219790672336240119225789213562187619432211921) (7265544237668942516008626972173528661803489397031169598215314189859540021273977198672245703110233555679803035216890361834238716464102268218994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7265544237668942516008626972173528661803489397031169598215314189859540021273977198672245703110233555679803035216890361834238716464102268218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7265544237668942516008626972173528661803489397031169598215314189859540021273977198672245703110233555679803035216890361834238716464102268218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1151616195338304841672683739911629932861218835479836377935337072116154300552316989278776219790672336240119225789213562187619432211921 : Int) * 7265544237668942516008626972173528661803489397031169598215314189859540021273977198672245703110233555679803035216890361834238716464102268218994140625 = (1151616195338304841672683739911629932861218835479836377935337072116154300552316989278776219790672336240119225789213562187619432211921 : Int) * 7265544237668942516008626972173528661803489397031169598215314189859540021273977198672245703110233555679803035216890361834238716464102268218994140625 := rfl
  have hBridge19 : (q11EdgeS000G030082P02LogP5 * (q11EdgeS000G030082P02LogY ^ 2)) = q11EdgeS000G030082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P02LogY ^ 2) 5 q11EdgeS000G030082P02LogP5 q11EdgeS000G030082P02LogP6 q11EdgeS000G030082P02LogP5_exact hBridge19
def q11EdgeS000G030082P02LogPositive : QI := ⟨((177262598153 : Rat) / 137438953472), ((709050392613 : Rat) / 549755813888)⟩
theorem q11EdgeS000G030082P02LogPositive_exact : logPos q11EdgeS000G030082P02LogArgument q11EdgeS000G030082P02LogK = q11EdgeS000G030082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082P02LogArgument q11EdgeS000G030082P02LogK q11EdgeS000G030082P02LogDown q11EdgeS000G030082P02LogUp q11EdgeS000G030082P02LogY q11EdgeS000G030082P02LogH0 q11EdgeS000G030082P02LogP6 q11EdgeS000G030082P02LogPositive
    q11EdgeS000G030082P02LogDown_exact q11EdgeS000G030082P02LogUp_exact q11EdgeS000G030082P02LogY_exact q11EdgeS000G030082P02LogH0_exact q11EdgeS000G030082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P02LogDown = N3.frac (998328294949) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082P02LogUp = N3.frac (499164147475) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G030082P02LogY = N3.frac (-101183332827) (2097839922725) := rfl
  have hBridge7 : q11EdgeS000G030082P02LogH0 = N3.frac (127218800637568396180542277570690366526551535527934869534548445878129973551516892388146443706269076702237099775003785140372668) (127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125) := rfl
  have hBridge8 : q11EdgeS000G030082P02LogP6 = N3.frac (1151616195338304841672683739911629932861218835479836377935337072116154300552316989278776219790672336240119225789213562187619432211921) (7265544237668942516008626972173528661803489397031169598215314189859540021273977198672245703110233555679803035216890361834238716464102268218994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998328294949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998328294948 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2097839922725 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097839922724 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101183332827 : Int) * 1 < (0 : Int) * 2097839922725 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101183332826 rfl
  have hBridge16 : q11EdgeS000G030082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G030082P02LogY) = N3.frac (101183332827) (2097839922725) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101183332827) (2097839922725))
  have hInt18 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101183332827 : Int) * (127218800637568396180542277570690366526551535527934869534548445878129973551516892388146443706269076702237099775003785140372668 : Int) * (266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625 : Int) = (-12872422246762842830712404852779780376418683951890949060093037974442421394227840953222564483147843414380448042001414807043124581057972436 : Int) * 2097839922725 * 127120087950552559055209004366811495739775066800607136392573130703724007830324768714183093585317961319546681010913848876953125 := rfl
  have hBridge22 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogH0) = N3.frac (-12872422246762842830712404852779780376418683951890949060093037974442421394227840953222564483147843414380448042001414807043124581057972436) (266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12872422246762842830712404852779780376418683951890949060093037974442421394227840953222564483147843414380448042001414807043124581057972436 : Int) * (266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625 : Int) = (-25744844493525685661424809705559560752837367903781898120186075948884842788455681906445128966295686828760896084002829614086249162115944872 : Int) * 1 * 266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogH0)) = N3.frac (-25744844493525685661424809705559560752837367903781898120186075948884842788455681906445128966295686828760896084002829614086249162115944872) (266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7265544237668942516008626972173528661803489397031169598215314189859540021273977198672245703110233555679803035216890361834238716464102268218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15241948762106483401916005082737866093168404855803225674336384017966533416833445182515995898414985654604019984242621730285136638206255487597031891345977783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101183332827 : Int) * (1151616195338304841672683739911629932861218835479836377935337072116154300552316989278776219790672336240119225789213562187619432211921 : Int) * (15241948762106483401916005082737866093168404855803225674336384017966533416833445182515995898414985654604019984242621730285136638206255487597031891345977783203125 : Int) = (116524364781879144656952698249789555064752369831237640476133370052360541796072479852201004934332503267885637413191557609412159228311567340030667 : Int) * 2097839922725 * 7265544237668942516008626972173528661803489397031169598215314189859540021273977198672245703110233555679803035216890361834238716464102268218994140625 := rfl
  have hBridge32 : ((-q11EdgeS000G030082P02LogY) * q11EdgeS000G030082P02LogP6) = N3.frac (116524364781879144656952698249789555064752369831237640476133370052360541796072479852201004934332503267885637413191557609412159228311567340030667) (15241948762106483401916005082737866093168404855803225674336384017966533416833445182515995898414985654604019984242621730285136638206255487597031891345977783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2097839922725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101183332827 : Int) * (-101183332827 : Int) * (4400932341378833971425625 : Int) = (10238066841979455811929 : Int) * 2097839922725 * 2097839922725 := rfl
  have hBridge37 : (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) = N3.frac (10238066841979455811929) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G030082P02LogY ^ 2) = (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogY) := pow_two q11EdgeS000G030082P02LogY
  have hBridge39 : (q11EdgeS000G030082P02LogY ^ 2) = N3.frac (10238066841979455811929) (4400932341378833971425625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4400932341378833971425625 - (10238066841979455811929 : Int) * 1) * (4400932341378833971425625 : Int) = (4390694274536854515613696 : Int) * 1 * 4400932341378833971425625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G030082P02LogY ^ 2)) = N3.frac (4390694274536854515613696) (4400932341378833971425625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15241948762106483401916005082737866093168404855803225674336384017966533416833445182515995898414985654604019984242621730285136638206255487597031891345977783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4400932341378833971425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15206490800446572593508927871621211066883612270755502968874326819883262910840024997084569006734201979622788327809905873305504913492971356160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4390694274536854515613696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (116524364781879144656952698249789555064752369831237640476133370052360541796072479852201004934332503267885637413191557609412159228311567340030667 : Int) * 4400932341378833971425625 * (15206490800446572593508927871621211066883612270755502968874326819883262910840024997084569006734201979622788327809905873305504913492971356160000000000000000000000 : Int) = (116524364781879144656952698249789555064752369831237640476133370052360541796072479852201004934332503267885637413191557609412159228311567340030667 : Int) * 15241948762106483401916005082737866093168404855803225674336384017966533416833445182515995898414985654604019984242621730285136638206255487597031891345977783203125 * (4390694274536854515613696 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G030082P02LogY) * q11EdgeS000G030082P02LogP6) / ((1 : Rat) - (q11EdgeS000G030082P02LogY ^ 2))) = N3.frac (116524364781879144656952698249789555064752369831237640476133370052360541796072479852201004934332503267885637413191557609412159228311567340030667) (15206490800446572593508927871621211066883612270755502968874326819883262910840024997084569006734201979622788327809905873305504913492971356160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15206490800446572593508927871621211066883612270755502968874326819883262910840024997084569006734201979622788327809905873305504913492971356160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7603245400223286296754463935810605533441806135377751484437163409941631455420012498542284503367100989811394163904952936652752456746485678080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (116524364781879144656952698249789555064752369831237640476133370052360541796072479852201004934332503267885637413191557609412159228311567340030667 : Int) * (7603245400223286296754463935810605533441806135377751484437163409941631455420012498542284503367100989811394163904952936652752456746485678080000000000000000000000 : Int) = (116524364781879144656952698249789555064752369831237640476133370052360541796072479852201004934332503267885637413191557609412159228311567340030667 : Int) * 1 * 15206490800446572593508927871621211066883612270755502968874326819883262910840024997084569006734201979622788327809905873305504913492971356160000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G030082P02LogY) * q11EdgeS000G030082P02LogP6) / ((1 : Rat) - (q11EdgeS000G030082P02LogY ^ 2)))) = N3.frac (116524364781879144656952698249789555064752369831237640476133370052360541796072479852201004934332503267885637413191557609412159228311567340030667) (7603245400223286296754463935810605533441806135377751484437163409941631455420012498542284503367100989811394163904952936652752456746485678080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G030082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G030082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G030082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G030082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499164147475 : Int) * 1099511627776 - (998328294949 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G030082P02LogUp - q11EdgeS000G030082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998328294949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998328294949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998328294949 : Int) = (1 : Int) * 1099511627776 * (998328294949 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G030082P02LogUp - q11EdgeS000G030082P02LogDown) / q11EdgeS000G030082P02LogDown) = N3.frac (1) (998328294949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7603245400223286296754463935810605533441806135377751484437163409941631455420012498542284503367100989811394163904952936652752456746485678080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (117089979163438608970018744611483325215003814484817372860332316513101124413468192477551181351853355243095470124136275224452387833895879442432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25744844493525685661424809705559560752837367903781898120186075948884842788455681906445128966295686828760896084002829614086249162115944872 : Int) * 7603245400223286296754463935810605533441806135377751484437163409941631455420012498542284503367100989811394163904952936652752456746485678080000000000000000000000 - (116524364781879144656952698249789555064752369831237640476133370052360541796072479852201004934332503267885637413191557609412159228311567340030667 : Int) * 266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625) * (117089979163438608970018744611483325215003814484817372860332316513101124413468192477551181351853355243095470124136275224452387833895879442432000000000000000000000 : Int) = (-11303774131656491207041565176723367614527292178459866320865200040806567250325899504449192323145088163746331700349186698296027080400575970800577081179957434888963 : Int) * 266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625 * 7603245400223286296754463935810605533441806135377751484437163409941631455420012498542284503367100989811394163904952936652752456746485678080000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P02LogY) * q11EdgeS000G030082P02LogP6) / ((1 : Rat) - (q11EdgeS000G030082P02LogY ^ 2))))) = N3.frac (-11303774131656491207041565176723367614527292178459866320865200040806567250325899504449192323145088163746331700349186698296027080400575970800577081179957434888963) (117089979163438608970018744611483325215003814484817372860332316513101124413468192477551181351853355243095470124136275224452387833895879442432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G030082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (117089979163438608970018744611483325215003814484817372860332316513101124413468192477551181351853355243095470124136275224452387833895879442432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4683599166537544358800749784459333008600152579392694914413292660524044976538727699102047254074134209723818804965451008978095513355835177697280000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11303774131656491207041565176723367614527292178459866320865200040806567250325899504449192323145088163746331700349186698296027080400575970800577081179957434888963 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 117089979163438608970018744611483325215003814484817372860332316513101124413468192477551181351853355243095470124136275224452387833895879442432000000000000000000000) * (4683599166537544358800749784459333008600152579392694914413292660524044976538727699102047254074134209723818804965451008978095513355835177697280000000000000000000 : Int) = (6040696149050557593557770359970351704824485887921258448420128746282882488978757562175782254165064395754726486811954242393247372924865015502139137289914956923013 : Int) * 117089979163438608970018744611483325215003814484817372860332316513101124413468192477551181351853355243095470124136275224452387833895879442432000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P02LogY) * q11EdgeS000G030082P02LogP6) / ((1 : Rat) - (q11EdgeS000G030082P02LogY ^ 2))))) + ((q11EdgeS000G030082P02LogK : Rat) * L2.lo)) = N3.frac (6040696149050557593557770359970351704824485887921258448420128746282882488978757562175782254165064395754726486811954242393247372924865015502139137289914956923013) (4683599166537544358800749784459333008600152579392694914413292660524044976538727699102047254074134209723818804965451008978095513355835177697280000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7603245400223286296754463935810605533441806135377751484437163409941631455420012498542284503367100989811394163904952936652752456746485678080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25744844493525685661424809705559560752837367903781898120186075948884842788455681906445128966295686828760896084002829614086249162115944872 : Int) * 7603245400223286296754463935810605533441806135377751484437163409941631455420012498542284503367100989811394163904952936652752456746485678080000000000000000000000 + (116524364781879144656952698249789555064752369831237640476133370052360541796072479852201004934332503267885637413191557609412159228311567340030667 : Int) * 266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625) * (585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 : Int) = (-56518870658282438090455649474228560901920930424707851632461046193436202927090509458722525020563543579776898614540430237091973770503008004530364245918416809722097 : Int) * 266677595482982384109430656729596015777371392845867387992879151779411697456495807711015358658524875169152348323965733609659671783447265625 * 7603245400223286296754463935810605533441806135377751484437163409941631455420012498542284503367100989811394163904952936652752456746485678080000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P02LogY) * q11EdgeS000G030082P02LogP6) / ((1 : Rat) - (q11EdgeS000G030082P02LogY ^ 2))))) = N3.frac (-56518870658282438090455649474228560901920930424707851632461046193436202927090509458722525020563543579776898614540430237091973770503008004530364245918416809722097) (585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998328294949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-56518870658282438090455649474228560901920930424707851632461046193436202927090509458722525020563543579776898614540430237091973770503008004530364245918416809722097 : Int) * 998328294949 + (1 : Int) * 585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000) * (585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 : Int) = (-56518870657696007856253882222109974146934220816743328036112134167742835099750839214014431131601026800568156332067986433396340752197402208690364245918416809722097 : Int) * 585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 * 998328294949 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P02LogY) * q11EdgeS000G030082P02LogP6) / ((1 : Rat) - (q11EdgeS000G030082P02LogY ^ 2))))) + ((q11EdgeS000G030082P02LogUp - q11EdgeS000G030082P02LogDown) / q11EdgeS000G030082P02LogDown)) = N3.frac (-56518870657696007856253882222109974146934220816743328036112134167742835099750839214014431131601026800568156332067986433396340752197402208690364245918416809722097) (585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G030082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-56518870657696007856253882222109974146934220816743328036112134167742835099750839214014431131601026800568156332067986433396340752197402208690364245918416809722097 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000) * (585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 : Int) = (755087018631906147374846138449435213118463163511828142872879997466498486002826676745335323498892145412279824834690760909670670966654967335324437199559698774523663 : Int) * 585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P02LogY) * q11EdgeS000G030082P02LogP6) / ((1 : Rat) - (q11EdgeS000G030082P02LogY ^ 2))))) + ((q11EdgeS000G030082P02LogUp - q11EdgeS000G030082P02LogDown) / q11EdgeS000G030082P02LogDown)) + ((q11EdgeS000G030082P02LogK : Rat) * L2.hi)) = N3.frac (755087018631906147374846138449435213118463163511828142872879997466498486002826676745335323498892145412279824834690760909670670966654967335324437199559698774523663) (585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4683599166537544358800749784459333008600152579392694914413292660524044976538727699102047254074134209723818804965451008978095513355835177697280000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418100785224 : Int) * 4683599166537544358800749784459333008600152579392694914413292660524044976538727699102047254074134209723818804965451008978095513355835177697280000000000000000000 ≤ (6040696149050557593557770359970351704824485887921258448420128746282882488978757562175782254165064395754726486811954242393247372924865015502139137289914956923013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1429696121066635282477982279608433127653914357846096196517986260097699331431863814681753650833040062870219846287963609272798524998136682680015515030943944409088 rfl
  have hInt115 : (6040696149050557593557770359970351704824485887921258448420128746282882488978757562175782254165064395754726486811954242393247372924865015502139137289914956923013 : Int) * 1099511627776 < ((1418100785224 : Int)+1) * 4683599166537544358800749784459333008600152579392694914413292660524044976538727699102047254074134209723818804965451008978095513355835177697280000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3253903045470909076322767504850899880946238221546598717895306400426345645106863884420293603241094146853598958677487399705296988357698495017264484969056055590911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P02LogY) * q11EdgeS000G030082P02LogP6) / ((1 : Rat) - (q11EdgeS000G030082P02LogY ^ 2))))) + ((q11EdgeS000G030082P02LogK : Rat) * L2.lo))) = N3.frac (1418100785224) 1099511627776 := root129_rdn_cert (1418100785224 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418100785226 : Int)-1) * 585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 < (755087018631906147374846138449435213118463163511828142872879997466498486002826676745335323498892145412279824834690760909670670966654967335324437199559698774523663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238068712451475841520166646780145670935883529933067551140813719159204495576365054270346138493896109804088037866808395262989011594909252022971350064745104160063487 rfl
  have hInt119 : (755087018631906147374846138449435213118463163511828142872879997466498486002826676745335323498892145412279824834690760909670670966654967335324437199559698774523663 : Int) * 1099511627776 ≤ (1418100785226 : Int) * 585449895817193044850093723057416626075019072424086864301661582565505622067340962387755906759266776215477350620681376122261939169479397212160000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347381183365717203329927076277270955139135542491019313160847863406301126490975908117409768265370666411389312753872980859272927574570145189188649935254895839936512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P02LogY) * q11EdgeS000G030082P02LogP6) / ((1 : Rat) - (q11EdgeS000G030082P02LogY ^ 2))))) + ((q11EdgeS000G030082P02LogUp - q11EdgeS000G030082P02LogDown) / q11EdgeS000G030082P02LogDown)) + ((q11EdgeS000G030082P02LogK : Rat) * L2.hi))) = N3.frac (1418100785226) 1099511627776 := root129_rup_cert (1418100785226 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G030082P02LogPositive.lo = N3.frac (177262598153) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G030082P02LogPositive.hi = N3.frac (709050392613) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418100785224 : Int) * 137438953472 = (177262598153 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P02LogY) * q11EdgeS000G030082P02LogP6) / ((1 : Rat) - (q11EdgeS000G030082P02LogY ^ 2))))) + ((q11EdgeS000G030082P02LogK : Rat) * L2.lo))) = q11EdgeS000G030082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418100785226 : Int) * 549755813888 = (709050392613 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G030082P02LogY * q11EdgeS000G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P02LogY) * q11EdgeS000G030082P02LogP6) / ((1 : Rat) - (q11EdgeS000G030082P02LogY ^ 2))))) + ((q11EdgeS000G030082P02LogUp - q11EdgeS000G030082P02LogDown) / q11EdgeS000G030082P02LogDown)) + ((q11EdgeS000G030082P02LogK : Rat) * L2.hi))) = q11EdgeS000G030082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G030082P02LogValue : QI := ⟨((177262598153 : Rat) / 137438953472), ((709050392613 : Rat) / 549755813888)⟩
theorem q11EdgeS000G030082P02LogValue_exact : logI q11EdgeS000G030082P02LogArgument = q11EdgeS000G030082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082P02LogArgument q11EdgeS000G030082P02LogK q11EdgeS000G030082P02LogPositive q11EdgeS000G030082P02LogValue q11EdgeS000G030082P02LogK_exact q11EdgeS000G030082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P02LogArgument = N3.frac (232695985467072298525628416257675285401) (64070091735380189716260827910025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt7 : (0 : Int) * 64070091735380189716260827910025000000 < (232695985467072298525628416257675285401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232695985467072298525628416257675285400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P02LogPositive.lo = N3.frac (177262598153) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G030082P02LogPositive.hi = N3.frac (709050392613) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G030082P02LogValue.lo = N3.frac (177262598153) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G030082P02LogValue.hi = N3.frac (709050392613) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (177262598153 : Int) * 137438953472 = (177262598153 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G030082P02LogPositive.lo = q11EdgeS000G030082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (709050392613 : Int) * 549755813888 = (709050392613 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G030082P02LogPositive.hi = q11EdgeS000G030082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082P02AtanMagnitude : Rat := ((15248352426543908549 : Rat) / 428641742000000000)
def q11EdgeS000G030082P02AtanReduced : Rat := ((428641742000000000 : Rat) / 15248352426543908549)
def q11EdgeS000G030082P02AtanRatio : Rat := ((428641742000000000 : Rat) / 15248352426543908549)
def q11EdgeS000G030082P02AtanDown : Rat := ((15454016483 : Rat) / 549755813888)
def q11EdgeS000G030082P02AtanUp : Rat := ((30908032967 : Rat) / 1099511627776)
def q11EdgeS000G030082P02AtanIndex : Nat := 0
theorem q11EdgeS000G030082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082P02AtanArgument = q11EdgeS000G030082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082P02AtanArgument = N3.frac (15248352426543908549) (428641742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (0 : Int) * 428641742000000000 ≤ (15248352426543908549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15248352426543908549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082P02AtanMagnitude = N3.frac (15248352426543908549) (428641742000000000) := rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15248352426543908549 : Int) * 428641742000000000 = (15248352426543908549 : Int) * 428641742000000000 := rfl
  have hBridge11 : q11EdgeS000G030082P02AtanArgument = q11EdgeS000G030082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082P02AtanMagnitude = q11EdgeS000G030082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G030082P02AtanMagnitude = N3.frac (15248352426543908549) (428641742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (1 : Int) * 428641742000000000 < (15248352426543908549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14819710684543908548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15248352426543908549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15248352426543908549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 428641742000000000 * (15248352426543908549 : Int) = (428641742000000000 : Int) * 1 * (15248352426543908549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082P02AtanMagnitude) = N3.frac (428641742000000000) (15248352426543908549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082P02AtanReduced = N3.frac (428641742000000000) (15248352426543908549) := rfl
  have hInt14 : (15248352426543908549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15248352426543908549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (428641742000000000 : Int) * 15248352426543908549 = (428641742000000000 : Int) * 15248352426543908549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082P02AtanMagnitude) = q11EdgeS000G030082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082P02AtanIndex_exact : atIdx q11EdgeS000G030082P02AtanReduced = q11EdgeS000G030082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G030082P02AtanReduced = N3.frac (428641742000000000) (15248352426543908549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (15248352426543908549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15248352426543908548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (428641742000000000 : Int) * 8 < (1 : Int) * 15248352426543908549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11819218490543908548 rfl
  have hBridge13 : q11EdgeS000G030082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082P02AtanIndex]
theorem q11EdgeS000G030082P02AtanRatio_exact : (q11EdgeS000G030082P02AtanReduced - (q11EdgeS000G030082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082P02AtanReduced * ((q11EdgeS000G030082P02AtanIndex : Rat) / 4)) = q11EdgeS000G030082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G030082P02AtanReduced = N3.frac (428641742000000000) (15248352426543908549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15248352426543908549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15248352426543908549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((428641742000000000 : Int) * 1 - (0 : Int) * 15248352426543908549) * (15248352426543908549 : Int) = (428641742000000000 : Int) * 15248352426543908549 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082P02AtanReduced - ((q11EdgeS000G030082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (428641742000000000) (15248352426543908549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15248352426543908549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428641742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15248352426543908549 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082P02AtanReduced * ((q11EdgeS000G030082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082P02AtanReduced * ((q11EdgeS000G030082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15248352426543908549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15248352426543908549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (428641742000000000 : Int) * 1 * (15248352426543908549 : Int) = (428641742000000000 : Int) * 15248352426543908549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P02AtanReduced - ((q11EdgeS000G030082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P02AtanReduced * ((q11EdgeS000G030082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (428641742000000000) (15248352426543908549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082P02AtanRatio = N3.frac (428641742000000000) (15248352426543908549) := rfl
  have hInt35 : (15248352426543908549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15248352426543908549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (428641742000000000 : Int) * 15248352426543908549 = (428641742000000000 : Int) * 15248352426543908549 := rfl
  have hBridge38 : ((q11EdgeS000G030082P02AtanReduced - ((q11EdgeS000G030082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P02AtanReduced * ((q11EdgeS000G030082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082P02AtanDown_exact : rdn q11EdgeS000G030082P02AtanRatio = q11EdgeS000G030082P02AtanDown := by
  have hBridge1 : q11EdgeS000G030082P02AtanRatio = N3.frac (428641742000000000) (15248352426543908549) := rfl
  have hInt2 : 0 < (15248352426543908549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30908032966 : Int) * 15248352426543908549 ≤ (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2355006913018773666 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 < ((30908032966 : Int)+1) * 15248352426543908549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12893345513525134882 rfl
  have hBridge5 : (rdn q11EdgeS000G030082P02AtanRatio) = N3.frac (30908032966) 1099511627776 := root129_rdn_cert (30908032966 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30908032966 : Int) * 549755813888 = (15454016483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082P02AtanRatio) = q11EdgeS000G030082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082P02AtanUp_exact : rup q11EdgeS000G030082P02AtanRatio = q11EdgeS000G030082P02AtanUp := by
  have hBridge1 : q11EdgeS000G030082P02AtanRatio = N3.frac (428641742000000000) (15248352426543908549) := rfl
  have hInt2 : 0 < (15248352426543908549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30908032967 : Int)-1) * 15248352426543908549 < (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2355006913018773665 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 ≤ (30908032967 : Int) * 15248352426543908549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12893345513525134883 rfl
  have hBridge5 : (rup q11EdgeS000G030082P02AtanRatio) = N3.frac (30908032967) 1099511627776 := root129_rup_cert (30908032967 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P02AtanUp = N3.frac (30908032967) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30908032967 : Int) * 1099511627776 = (30908032967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082P02AtanRatio) = q11EdgeS000G030082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082P02AtanH0 : Rat := ((8735488419046598680918271827359059315918840407856365736252338507874529821851727360809483073800297621503189998770139959117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G030082P02AtanH1 : Rat := ((9632406191900096040547377267839047294782112419965151420754573139999634105214887301953771246940187 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G030082P02AtanH2 : Rat := ((19120848910637199962128596567521387803711339276325330746710372561421743037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G030082P02AtanH3 : Rat := ((9037487043665775141594348259774698214430937151855 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G030082P02AtanH4 : Rat := ((3322396564311118709238383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G030082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P02AtanP1 : Rat := ((238826625456835689289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G030082P02AtanP2 : Rat := ((57038157027099676913579886258155749325521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G030082P02AtanP3 : Rat := ((13622230565059315157110000858243683759071007537667682874044569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G030082P02AtanP4 : Rat := ((3253351357048080253626482457690074991017376713576471407144495051033236246421921441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G030082P02AtanP5 : Rat := ((776986926029209979399120106971469961604897584112584119900605480062725731421233536051704166419043145449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G030082P02AtanP6 : Rat := ((185565165567636228717306779804549666327388167651593837900780164053674101388895715222020239617121514566125521792024598395761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G030082P02AtanH6_exact : hsum (-q11EdgeS000G030082P02AtanDown ^ 2) 6 0 = q11EdgeS000G030082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge8 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (-238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082P02AtanH5_exact : hsum (-q11EdgeS000G030082P02AtanDown ^ 2) 5 1 = q11EdgeS000G030082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge8 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (-238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-238826625456835689289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH6)) = q11EdgeS000G030082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P02AtanDown ^ 2) 5 0 q11EdgeS000G030082P02AtanH6 q11EdgeS000G030082P02AtanH5 q11EdgeS000G030082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_89a809dc631a83e1 : q11EdgeS000G030082P02AtanH4 = N3.frac (3322396564311118709238383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanH4_exact : hsum (-q11EdgeS000G030082P02AtanDown ^ 2) 4 2 = q11EdgeS000G030082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge8 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (-238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P02AtanH4 = N3.frac (3322396564311118709238383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89a809dc631a83e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238826625456835689289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-238826625456835689289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH5) = N3.frac (-238826625456835689289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-238826625456835689289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322396564311118709238383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH5)) = N3.frac (3322396564311118709238383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322396564311118709238383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322396564311118709238383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH5)) = q11EdgeS000G030082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P02AtanDown ^ 2) 4 1 q11EdgeS000G030082P02AtanH5 q11EdgeS000G030082P02AtanH4 q11EdgeS000G030082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_285b960546b83012 : q11EdgeS000G030082P02AtanH3 = N3.frac (9037487043665775141594348259774698214430937151855) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanH3_exact : hsum (-q11EdgeS000G030082P02AtanDown ^ 2) 3 3 = q11EdgeS000G030082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge8 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (-238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P02AtanH3 = N3.frac (9037487043665775141594348259774698214430937151855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_285b960546b83012
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P02AtanH4 = N3.frac (3322396564311118709238383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89a809dc631a83e1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-238826625456835689289 : Int) * (3322396564311118709238383 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-793476759883809255850234665328995670020779687 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH4) = N3.frac (-793476759883809255850234665328995670020779687) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-793476759883809255850234665328995670020779687 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037487043665775141594348259774698214430937151855 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH4)) = N3.frac (9037487043665775141594348259774698214430937151855) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037487043665775141594348259774698214430937151855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037487043665775141594348259774698214430937151855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH4)) = q11EdgeS000G030082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P02AtanDown ^ 2) 3 2 q11EdgeS000G030082P02AtanH4 q11EdgeS000G030082P02AtanH3 q11EdgeS000G030082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9073a81a7c721992 : q11EdgeS000G030082P02AtanH2 = N3.frac (19120848910637199962128596567521387803711339276325330746710372561421743037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanH2_exact : hsum (-q11EdgeS000G030082P02AtanDown ^ 2) 2 4 = q11EdgeS000G030082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge8 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (-238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P02AtanH2 = N3.frac (19120848910637199962128596567521387803711339276325330746710372561421743037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9073a81a7c721992
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P02AtanH3 = N3.frac (9037487043665775141594348259774698214430937151855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_285b960546b83012
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-238826625456835689289 : Int) * (9037487043665775141594348259774698214430937151855 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2158392533248571328109336542105350096626958906196156840028917389981095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH3) = N3.frac (-2158392533248571328109336542105350096626958906196156840028917389981095) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2158392533248571328109336542105350096626958906196156840028917389981095 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19120848910637199962128596567521387803711339276325330746710372561421743037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH3)) = N3.frac (19120848910637199962128596567521387803711339276325330746710372561421743037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19120848910637199962128596567521387803711339276325330746710372561421743037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19120848910637199962128596567521387803711339276325330746710372561421743037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH3)) = q11EdgeS000G030082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P02AtanDown ^ 2) 2 3 q11EdgeS000G030082P02AtanH3 q11EdgeS000G030082P02AtanH2 q11EdgeS000G030082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7a36ead98dcf5b23 : q11EdgeS000G030082P02AtanH1 = N3.frac (9632406191900096040547377267839047294782112419965151420754573139999634105214887301953771246940187) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanH1_exact : hsum (-q11EdgeS000G030082P02AtanDown ^ 2) 1 5 = q11EdgeS000G030082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge8 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (-238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P02AtanH1 = N3.frac (9632406191900096040547377267839047294782112419965151420754573139999634105214887301953771246940187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7a36ead98dcf5b23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P02AtanH2 = N3.frac (19120848910637199962128596567521387803711339276325330746710372561421743037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9073a81a7c721992
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-238826625456835689289 : Int) * (19120848910637199962128596567521387803711339276325330746710372561421743037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4566567821197495258287070543111659773058374261153068654930989042021298209487054595139731230693 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH2) = N3.frac (-4566567821197495258287070543111659773058374261153068654930989042021298209487054595139731230693) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4566567821197495258287070543111659773058374261153068654930989042021298209487054595139731230693 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632406191900096040547377267839047294782112419965151420754573139999634105214887301953771246940187 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH2)) = N3.frac (9632406191900096040547377267839047294782112419965151420754573139999634105214887301953771246940187) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632406191900096040547377267839047294782112419965151420754573139999634105214887301953771246940187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632406191900096040547377267839047294782112419965151420754573139999634105214887301953771246940187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH2)) = q11EdgeS000G030082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P02AtanDown ^ 2) 1 4 q11EdgeS000G030082P02AtanH2 q11EdgeS000G030082P02AtanH1 q11EdgeS000G030082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_18af2c5f1f7a840c : q11EdgeS000G030082P02AtanH0 = N3.frac (8735488419046598680918271827359059315918840407856365736252338507874529821851727360809483073800297621503189998770139959117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanH0_exact : hsum (-q11EdgeS000G030082P02AtanDown ^ 2) 0 6 = q11EdgeS000G030082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge8 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (-238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P02AtanH0 = N3.frac (8735488419046598680918271827359059315918840407856365736252338507874529821851727360809483073800297621503189998770139959117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_18af2c5f1f7a840c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P02AtanH1 = N3.frac (9632406191900096040547377267839047294782112419965151420754573139999634105214887301953771246940187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7a36ead98dcf5b23
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-238826625456835689289 : Int) * (9632406191900096040547377267839047294782112419965151420754573139999634105214887301953771246940187 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2300475065841029196728105248788481495642572762051716831875037451001438195494064377744610882981271002087824360299557043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH1) = N3.frac (-2300475065841029196728105248788481495642572762051716831875037451001438195494064377744610882981271002087824360299557043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2300475065841029196728105248788481495642572762051716831875037451001438195494064377744610882981271002087824360299557043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735488419046598680918271827359059315918840407856365736252338507874529821851727360809483073800297621503189998770139959117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH1)) = N3.frac (8735488419046598680918271827359059315918840407856365736252338507874529821851727360809483073800297621503189998770139959117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735488419046598680918271827359059315918840407856365736252338507874529821851727360809483073800297621503189998770139959117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735488419046598680918271827359059315918840407856365736252338507874529821851727360809483073800297621503189998770139959117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P02AtanDown ^ 2)) * q11EdgeS000G030082P02AtanH1)) = q11EdgeS000G030082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P02AtanDown ^ 2) 0 5 q11EdgeS000G030082P02AtanH1 q11EdgeS000G030082P02AtanH0 q11EdgeS000G030082P02AtanH1_exact hBridge33
theorem q11EdgeS000G030082P02AtanP0_exact : (q11EdgeS000G030082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G030082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_91190bd8f9366547 : q11EdgeS000G030082P02AtanP1 = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanP1_exact : (q11EdgeS000G030082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G030082P02AtanP1 = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_91190bd8f9366547
  have hBridge2 : q11EdgeS000G030082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge10 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (238826625456835689289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P02AtanP0 * (q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238826625456835689289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (238826625456835689289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P02AtanP0 * (q11EdgeS000G030082P02AtanDown ^ 2)) = q11EdgeS000G030082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P02AtanDown ^ 2) 0 q11EdgeS000G030082P02AtanP0 q11EdgeS000G030082P02AtanP1 q11EdgeS000G030082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6770ef96417e62c : q11EdgeS000G030082P02AtanP2 = N3.frac (57038157027099676913579886258155749325521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanP2_exact : (q11EdgeS000G030082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G030082P02AtanP2 = N3.frac (57038157027099676913579886258155749325521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c6770ef96417e62c
  have hBridge2 : q11EdgeS000G030082P02AtanP1 = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_91190bd8f9366547
  have hBridge3 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge10 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238826625456835689289 : Int) * (238826625456835689289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (57038157027099676913579886258155749325521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P02AtanP1 * (q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (57038157027099676913579886258155749325521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57038157027099676913579886258155749325521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (57038157027099676913579886258155749325521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P02AtanP1 * (q11EdgeS000G030082P02AtanDown ^ 2)) = q11EdgeS000G030082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P02AtanDown ^ 2) 1 q11EdgeS000G030082P02AtanP1 q11EdgeS000G030082P02AtanP2 q11EdgeS000G030082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7371558968b0da8c : q11EdgeS000G030082P02AtanP3 = N3.frac (13622230565059315157110000858243683759071007537667682874044569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanP3_exact : (q11EdgeS000G030082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G030082P02AtanP3 = N3.frac (13622230565059315157110000858243683759071007537667682874044569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7371558968b0da8c
  have hBridge2 : q11EdgeS000G030082P02AtanP2 = N3.frac (57038157027099676913579886258155749325521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c6770ef96417e62c
  have hBridge3 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge10 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57038157027099676913579886258155749325521 : Int) * (238826625456835689289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13622230565059315157110000858243683759071007537667682874044569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P02AtanP2 * (q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (13622230565059315157110000858243683759071007537667682874044569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13622230565059315157110000858243683759071007537667682874044569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13622230565059315157110000858243683759071007537667682874044569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P02AtanP2 * (q11EdgeS000G030082P02AtanDown ^ 2)) = q11EdgeS000G030082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P02AtanDown ^ 2) 2 q11EdgeS000G030082P02AtanP2 q11EdgeS000G030082P02AtanP3 q11EdgeS000G030082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8e93d37bbf5cf0c7 : q11EdgeS000G030082P02AtanP4 = N3.frac (3253351357048080253626482457690074991017376713576471407144495051033236246421921441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanP4_exact : (q11EdgeS000G030082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G030082P02AtanP4 = N3.frac (3253351357048080253626482457690074991017376713576471407144495051033236246421921441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e93d37bbf5cf0c7
  have hBridge2 : q11EdgeS000G030082P02AtanP3 = N3.frac (13622230565059315157110000858243683759071007537667682874044569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7371558968b0da8c
  have hBridge3 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge10 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13622230565059315157110000858243683759071007537667682874044569 : Int) * (238826625456835689289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3253351357048080253626482457690074991017376713576471407144495051033236246421921441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P02AtanP3 * (q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (3253351357048080253626482457690074991017376713576471407144495051033236246421921441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3253351357048080253626482457690074991017376713576471407144495051033236246421921441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3253351357048080253626482457690074991017376713576471407144495051033236246421921441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P02AtanP3 * (q11EdgeS000G030082P02AtanDown ^ 2)) = q11EdgeS000G030082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P02AtanDown ^ 2) 3 q11EdgeS000G030082P02AtanP3 q11EdgeS000G030082P02AtanP4 q11EdgeS000G030082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9c777c75242f308d : q11EdgeS000G030082P02AtanP5 = N3.frac (776986926029209979399120106971469961604897584112584119900605480062725731421233536051704166419043145449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanP5_exact : (q11EdgeS000G030082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G030082P02AtanP5 = N3.frac (776986926029209979399120106971469961604897584112584119900605480062725731421233536051704166419043145449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9c777c75242f308d
  have hBridge2 : q11EdgeS000G030082P02AtanP4 = N3.frac (3253351357048080253626482457690074991017376713576471407144495051033236246421921441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e93d37bbf5cf0c7
  have hBridge3 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge10 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3253351357048080253626482457690074991017376713576471407144495051033236246421921441 : Int) * (238826625456835689289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (776986926029209979399120106971469961604897584112584119900605480062725731421233536051704166419043145449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P02AtanP4 * (q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (776986926029209979399120106971469961604897584112584119900605480062725731421233536051704166419043145449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (776986926029209979399120106971469961604897584112584119900605480062725731421233536051704166419043145449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (776986926029209979399120106971469961604897584112584119900605480062725731421233536051704166419043145449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P02AtanP4 * (q11EdgeS000G030082P02AtanDown ^ 2)) = q11EdgeS000G030082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P02AtanDown ^ 2) 4 q11EdgeS000G030082P02AtanP4 q11EdgeS000G030082P02AtanP5 q11EdgeS000G030082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_739af97bd29b0e6f : q11EdgeS000G030082P02AtanP6 = N3.frac (185565165567636228717306779804549666327388167651593837900780164053674101388895715222020239617121514566125521792024598395761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanP6_exact : (q11EdgeS000G030082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G030082P02AtanP6 = N3.frac (185565165567636228717306779804549666327388167651593837900780164053674101388895715222020239617121514566125521792024598395761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_739af97bd29b0e6f
  have hBridge2 : q11EdgeS000G030082P02AtanP5 = N3.frac (776986926029209979399120106971469961604897584112584119900605480062725731421233536051704166419043145449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9c777c75242f308d
  have hBridge3 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15454016483 : Int) * (15454016483 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238826625456835689289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P02AtanDown ^ 2) = (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanDown) := pow_two q11EdgeS000G030082P02AtanDown
  have hBridge10 : (q11EdgeS000G030082P02AtanDown ^ 2) = N3.frac (238826625456835689289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (776986926029209979399120106971469961604897584112584119900605480062725731421233536051704166419043145449 : Int) * (238826625456835689289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (185565165567636228717306779804549666327388167651593837900780164053674101388895715222020239617121514566125521792024598395761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P02AtanP5 * (q11EdgeS000G030082P02AtanDown ^ 2)) = N3.frac (185565165567636228717306779804549666327388167651593837900780164053674101388895715222020239617121514566125521792024598395761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185565165567636228717306779804549666327388167651593837900780164053674101388895715222020239617121514566125521792024598395761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (185565165567636228717306779804549666327388167651593837900780164053674101388895715222020239617121514566125521792024598395761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P02AtanP5 * (q11EdgeS000G030082P02AtanDown ^ 2)) = q11EdgeS000G030082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P02AtanDown ^ 2) 5 q11EdgeS000G030082P02AtanP5 q11EdgeS000G030082P02AtanP6 q11EdgeS000G030082P02AtanP5_exact hBridge19
def q11EdgeS000G030082P02AtanSeries : QI := ⟨((530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997 : Rat) / (45045 * 2 ^ 507)), ((530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G030082P02AtanShifted : QI := ⟨((530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997 : Rat) / (45045 * 2 ^ 507)), ((530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G030082P02AtanPositive : QI := ⟨((555346442530323649214582869624054937330871967015692444204544494435950316276564356465924194920881472365335265752273551030873806119263857120846319739914554484494413323538721 : Rat) / (859165191650390625 * 2 ^ 507)), ((555346442530651053720120805090353436305670789823746106201220439611719187566860068782240835841376073626764252133093162809826261494180729322315808941843134657400445837274847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G030082P02AtanValue : QI := ⟨((1696208930643 : Rat) / 1099511627776), ((1696208930645 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_727983b17e46934b : q11EdgeS000G030082P02AtanSeries.lo = N3.frac (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_995a2fd681f11a0c : q11EdgeS000G030082P02AtanSeries.hi = N3.frac (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanSeries_exact : atser q11EdgeS000G030082P02AtanRatio = q11EdgeS000G030082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082P02AtanRatio q11EdgeS000G030082P02AtanDown q11EdgeS000G030082P02AtanUp q11EdgeS000G030082P02AtanH0 q11EdgeS000G030082P02AtanP6 q11EdgeS000G030082P02AtanSeries
    q11EdgeS000G030082P02AtanDown_exact q11EdgeS000G030082P02AtanUp_exact q11EdgeS000G030082P02AtanH0_exact q11EdgeS000G030082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P02AtanDown = N3.frac (15454016483) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G030082P02AtanUp = N3.frac (30908032967) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082P02AtanH0 = N3.frac (8735488419046598680918271827359059315918840407856365736252338507874529821851727360809483073800297621503189998770139959117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_18af2c5f1f7a840c
  have hBridge7 : q11EdgeS000G030082P02AtanP6 = N3.frac (185565165567636228717306779804549666327388167651593837900780164053674101388895715222020239617121514566125521792024598395761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_739af97bd29b0e6f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15454016483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15454016483 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15454016483 : Int) * (8735488419046598680918271827359059315918840407856365736252338507874529821851727360809483073800297621503189998770139959117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (134998382015001747159997030395881433027584463953258718784520069947988609162771648215971839645219304893015993478074492656411064125511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanH0) = N3.frac (134998382015001747159997030395881433027584463953258718784520069947988609162771648215971839645219304893015993478074492656411064125511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15454016483 : Int) * (185565165567636228717306779804549666327388167651593837900780164053674101388895715222020239617121514566125521792024598395761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2867727127352874329945216922467162061815606817226898572139886773844923659574207576209174787602605495118828407220923841549545851328563 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanP6) = N3.frac (2867727127352874329945216922467162061815606817226898572139886773844923659574207576209174787602605495118828407220923841549545851328563) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2867727127352874329945216922467162061815606817226898572139886773844923659574207576209174787602605495118828407220923841549545851328563 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2867727127352874329945216922467162061815606817226898572139886773844923659574207576209174787602605495118828407220923841549545851328563 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanP6) / (13 : Rat)) = N3.frac (2867727127352874329945216922467162061815606817226898572139886773844923659574207576209174787602605495118828407220923841549545851328563) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((134998382015001747159997030395881433027584463953258718784520069947988609162771648215971839645219304893015993478074492656411064125511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2867727127352874329945216922467162061815606817226898572139886773844923659574207576209174787602605495118828407220923841549545851328563 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanH0) - ((q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanP6) / (13 : Rat))) = N3.frac (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((134998382015001747159997030395881433027584463953258718784520069947988609162771648215971839645219304893015993478074492656411064125511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2867727127352874329945216922467162061815606817226898572139886773844923659574207576209174787602605495118828407220923841549545851328563 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530409846278438105198171449896059497335677892726247064821620479286395729559010266703982421846158261250997113157468228368119260063772066624310619477738752587 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanH0) + ((q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanP6) / (13 : Rat))) = N3.frac (530409846278438105198171449896059497335677892726247064821620479286395729559010266703982421846158261250997113157468228368119260063772066624310619477738752587) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30908032967 : Int) * 549755813888 - (15454016483 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G030082P02AtanUp - q11EdgeS000G030082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((530409846278438105198171449896059497335677892726247064821620479286395729559010266703982421846158261250997113157468228368119260063772066624310619477738752587 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanH0) + ((q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P02AtanUp - q11EdgeS000G030082P02AtanDown)) = N3.frac (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082P02AtanSeries.lo = N3.frac (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_727983b17e46934b
  have hBridge52 : q11EdgeS000G030082P02AtanSeries.hi = N3.frac (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_995a2fd681f11a0c
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanH0) - ((q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanP6) / (13 : Rat))) = q11EdgeS000G030082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanH0) + ((q11EdgeS000G030082P02AtanDown * q11EdgeS000G030082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P02AtanUp - q11EdgeS000G030082P02AtanDown)) = q11EdgeS000G030082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b8af92f87ad53969 : q11EdgeS000G030082P02AtanShifted.lo = N3.frac (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5de90c6cea0136d5 : q11EdgeS000G030082P02AtanShifted.hi = N3.frac (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanShifted_exact : atanS q11EdgeS000G030082P02AtanReduced = q11EdgeS000G030082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082P02AtanReduced q11EdgeS000G030082P02AtanRatio q11EdgeS000G030082P02AtanIndex q11EdgeS000G030082P02AtanSeries q11EdgeS000G030082P02AtanShifted
    q11EdgeS000G030082P02AtanIndex_exact q11EdgeS000G030082P02AtanRatio_exact q11EdgeS000G030082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P02AtanSeries.lo = N3.frac (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_727983b17e46934b
  have hBridge5 : q11EdgeS000G030082P02AtanSeries.hi = N3.frac (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_995a2fd681f11a0c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082P02AtanSeries.lo) = N3.frac (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082P02AtanSeries.hi) = N3.frac (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082P02AtanShifted.lo = N3.frac (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8af92f87ad53969
  have hBridge17 : q11EdgeS000G030082P02AtanShifted.hi = N3.frac (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5de90c6cea0136d5
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082P02AtanSeries.lo) = q11EdgeS000G030082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082P02AtanSeries.hi) = q11EdgeS000G030082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8139547909f43db1 : q11EdgeS000G030082P02AtanPositive.lo = N3.frac (555346442530323649214582869624054937330871967015692444204544494435950316276564356465924194920881472365335265752273551030873806119263857120846319739914554484494413323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9325a20e45ed6c12 : q11EdgeS000G030082P02AtanPositive.hi = N3.frac (555346442530651053720120805090353436305670789823746106201220439611719187566860068782240835841376073626764252133093162809826261494180729322315808941843134657400445837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G030082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P02AtanPositive_exact : atanP q11EdgeS000G030082P02AtanMagnitude = q11EdgeS000G030082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082P02AtanMagnitude q11EdgeS000G030082P02AtanReduced q11EdgeS000G030082P02AtanShifted q11EdgeS000G030082P02AtanPositive
    q11EdgeS000G030082P02AtanReduced_exact q11EdgeS000G030082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P02AtanMagnitude = N3.frac (15248352426543908549) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (1 : Int) * 428641742000000000 < (15248352426543908549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14819710684543908548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082P02AtanShifted.lo = N3.frac (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8af92f87ad53969
  have hBridge24 : q11EdgeS000G030082P02AtanShifted.hi = N3.frac (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5de90c6cea0136d5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (530409846295603530423877488722058526536853817560529975385138988257398015355680783058369182387945271555256756204452408557616789522796169903665299752594934347 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555346442530323649214582869624054937330871967015692444204544494435950316276564356465924194920881472365335265752273551030873806119263857120846319739914554484494413323538721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P02AtanShifted.hi) = N3.frac (555346442530323649214582869624054937330871967015692444204544494435950316276564356465924194920881472365335265752273551030873806119263857120846319739914554484494413323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (530409846278438105178298100903504078229157539453549631733238324043013322454080851361237100885309002747867531879382172286945779201731064402372266728031810997 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555346442530651053720120805090353436305670789823746106201220439611719187566860068782240835841376073626764252133093162809826261494180729322315808941843134657400445837274847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P02AtanShifted.lo) = N3.frac (555346442530651053720120805090353436305670789823746106201220439611719187566860068782240835841376073626764252133093162809826261494180729322315808941843134657400445837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082P02AtanPositive.lo = N3.frac (555346442530323649214582869624054937330871967015692444204544494435950316276564356465924194920881472365335265752273551030873806119263857120846319739914554484494413323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8139547909f43db1
  have hBridge46 : q11EdgeS000G030082P02AtanPositive.hi = N3.frac (555346442530651053720120805090353436305670789823746106201220439611719187566860068782240835841376073626764252133093162809826261494180729322315808941843134657400445837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9325a20e45ed6c12
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (555346442530323649214582869624054937330871967015692444204544494435950316276564356465924194920881472365335265752273551030873806119263857120846319739914554484494413323538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555346442530323649214582869624054937330871967015692444204544494435950316276564356465924194920881472365335265752273551030873806119263857120846319739914554484494413323538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P02AtanShifted.hi) = q11EdgeS000G030082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (555346442530651053720120805090353436305670789823746106201220439611719187566860068782240835841376073626764252133093162809826261494180729322315808941843134657400445837274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555346442530651053720120805090353436305670789823746106201220439611719187566860068782240835841376073626764252133093162809826261494180729322315808941843134657400445837274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P02AtanShifted.lo) = q11EdgeS000G030082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082P02AtanValue_exact : atanI q11EdgeS000G030082P02AtanArgument = q11EdgeS000G030082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082P02AtanArgument q11EdgeS000G030082P02AtanMagnitude q11EdgeS000G030082P02AtanPositive q11EdgeS000G030082P02AtanValue
    q11EdgeS000G030082P02AtanMagnitude_exact q11EdgeS000G030082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P02AtanArgument = N3.frac (15248352426543908549) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (0 : Int) * 428641742000000000 ≤ (15248352426543908549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15248352426543908549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P02AtanPositive.lo = N3.frac (555346442530323649214582869624054937330871967015692444204544494435950316276564356465924194920881472365335265752273551030873806119263857120846319739914554484494413323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8139547909f43db1
  have hBridge10 : q11EdgeS000G030082P02AtanPositive.hi = N3.frac (555346442530651053720120805090353436305670789823746106201220439611719187566860068782240835841376073626764252133093162809826261494180729322315808941843134657400445837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9325a20e45ed6c12
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1696208930643 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (555346442530323649214582869624054937330871967015692444204544494435950316276564356465924194920881472365335265752273551030873806119263857120846319739914554484494413323538721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 138737263077383470326072309076616210745862693210195813820280428974097808159027834894718605496430796884829989362720496512541583452838709321070489929739345742201263275114496 rfl
  have hInt13 : (555346442530323649214582869624054937330871967015692444204544494435950316276564356465924194920881472365335265752273551030873806119263857120846319739914554484494413323538721 : Int) * 1099511627776 < ((1696208930643 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 221247795352015237034142851796428720434798051330843867435273427656493858977321201542578516839556392467859685164930732487971578952213555156681422973735854257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G030082P02AtanPositive.lo) = N3.frac (1696208930643) 1099511627776 := root129_rdn_cert (1696208930643 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1696208930645 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (555346442530651053720120805090353436305670789823746106201220439611719187566860068782240835841376073626764252133093162809826261494180729322315808941843134657400445837274847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 138737265473196594034161345490092147376879052992034913957692677086778222329400061586931515134291346936846686935466572898878935972069136455066921434695487210190240871350271 rfl
  have hInt17 : (555346442530651053720120805090353436305670789823746106201220439611719187566860068782240835841376073626764252133093162809826261494180729322315808941843134657400445837274847 : Int) * 1099511627776 ≤ (1696208930645 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 221247792956202113326053815382952783803781691549004767297861179543813444806948974850365607201695842415842987592184656101634226432983128022684991468779712789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G030082P02AtanPositive.hi) = N3.frac (1696208930645) 1099511627776 := root129_rup_cert (1696208930645 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082P02AtanValue.lo = N3.frac (1696208930643) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G030082P02AtanValue.hi = N3.frac (1696208930645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696208930643 : Int) * 1099511627776 = (1696208930643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082P02AtanPositive.lo) = q11EdgeS000G030082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696208930645 : Int) * 1099511627776 = (1696208930645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082P02AtanPositive.hi) = q11EdgeS000G030082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082P02 : EV := ⟨⟨((-652995594375 : Rat) / 1099511627776), ((-163248898593 : Rat) / 274877906944)⟩, ⟨((177262598153 : Rat) / 274877906944), ((709050392613 : Rat) / 1099511627776)⟩, ⟨((1696208930643 : Rat) / 1099511627776), ((1696208930645 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G030082P02AtU_exact : edge q11EdgeS000G030082P02U q11EdgeS000G030082Y = q11EdgeS000G030082P02 := by
  refine q11Edge082_exact q11EdgeS000G030082P02U q11EdgeS000G030082Y q11EdgeS000G030082P02LogArgument q11EdgeS000G030082P02AtanArgument q11EdgeS000G030082P02LogValue q11EdgeS000G030082P02AtanValue q11EdgeS000G030082P02
    q11EdgeS000G030082P02LogArgument_exact q11EdgeS000G030082P02AtanArgument_exact q11EdgeS000G030082P02LogValue_exact q11EdgeS000G030082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P02U = N3.frac (15248352426543908549) (8004379534691005000) := rfl
  have hBridge5 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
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
  have hInt17 : 0 < (8004379534691005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8004379534691004999 rfl
  have hInt18 : (0 : Int) * 8004379534691005000 ≤ (15248352426543908549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15248352426543908549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082P02LogValue.lo = N3.frac (177262598153) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G030082P02LogValue.hi = N3.frac (709050392613) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (177262598153 : Int) * (274877906944 : Int) = (177262598153 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.lo) = N3.frac (177262598153) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (709050392613 : Int) * (1099511627776 : Int) = (709050392613 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.hi) = N3.frac (709050392613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082P02AtanValue.lo = N3.frac (1696208930643) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G030082P02AtanValue.hi = N3.frac (1696208930645) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((177262598153 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-97615308791 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.lo) - (1 : Rat)) = N3.frac (-97615308791) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2200227092881252092183838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15248352426543908549 : Int) * (-97615308791 : Int) * (2200227092881252092183838720000 : Int) = (-1488472630671077777930699754259 : Int) * 8004379534691005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1488472630671077777930699754259) (2200227092881252092183838720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (1696208930643 : Int) * (13751419330507825576148992 : Int) = (1136040548166832343915625 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082P02AtanValue.lo) = N3.frac (1136040548166832343915625) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2200227092881252092183838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2200227092881252092183838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1488472630671077777930699754259 : Int) * 13751419330507825576148992 + (1136040548166832343915625 : Int) * 2200227092881252092183838720000) * (2200227092881252092183838720000 : Int) = (-1306706142964384602904199754259 : Int) * 2200227092881252092183838720000 * 13751419330507825576148992 := rfl
  have hBridge57 : ((q11EdgeS000G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P02AtanValue.lo)) = N3.frac (-1306706142964384602904199754259) (2200227092881252092183838720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((709050392613 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390461235163 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.hi) - (1 : Rat)) = N3.frac (-390461235163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15248352426543908549 : Int) * (-390461235163 : Int) * (8800908371525008368735354880000 : Int) = (-5953890522669062759296255108487 : Int) * 8004379534691005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.hi) - (1 : Rat))) = N3.frac (-5953890522669062759296255108487) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (1696208930645 : Int) * (13751419330507825576148992 : Int) = (1136040548168171849359375 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082P02AtanValue.hi) = N3.frac (1136040548168171849359375) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5953890522669062759296255108487 : Int) * 13751419330507825576148992 + (1136040548168171849359375 : Int) * 8800908371525008368735354880000) * (8800908371525008368735354880000 : Int) = (-5226824571841432775706255108487 : Int) * 8800908371525008368735354880000 * 13751419330507825576148992 := rfl
  have hBridge77 : ((q11EdgeS000G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P02AtanValue.hi)) = N3.frac (-5226824571841432775706255108487) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2200227092881252092183838720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-652995594375 : Int) * 2200227092881252092183838720000 ≤ (-1306706142964384602904199754259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302456496490007943566921302016 rfl
  have hInt80 : (-1306706142964384602904199754259 : Int) * 1099511627776 < ((-652995594375 : Int)+1) * 2200227092881252092183838720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1897770596391244148616917417983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P02AtanValue.lo))) = N3.frac (-652995594375) 1099511627776 := root129_rdn_cert (-652995594375 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8800908371525008368735354880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-652995594372 : Int)-1) * 8800908371525008368735354880000 < (-5226824571841432775706255108487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1316343199279747847029247705087 rfl
  have hInt84 : (-5226824571841432775706255108487 : Int) * 1099511627776 ≤ (-652995594372 : Int) * 8800908371525008368735354880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7484565172245260521706107174912 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P02AtanValue.hi))) = N3.frac (-652995594372) 1099511627776 := root129_rup_cert (-652995594372 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082P02.g.lo = N3.frac (-652995594375) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-652995594375 : Int) * 1099511627776 = (-652995594375 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P02AtanValue.lo))) = q11EdgeS000G030082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082P02.g.hi = N3.frac (-163248898593) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-652995594372 : Int) * 274877906944 = (-163248898593 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P02AtanValue.hi))) = q11EdgeS000G030082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082P02.l.lo = N3.frac (177262598153) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (177262598153 : Int) * 274877906944 = (177262598153 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.lo) = q11EdgeS000G030082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082P02.l.hi = N3.frac (709050392613) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (709050392613 : Int) * 1099511627776 = (709050392613 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P02LogValue.hi) = q11EdgeS000G030082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082P02.a.lo = N3.frac (1696208930643) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1696208930643 : Int) * 1099511627776 = (1696208930643 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G030082P02AtanValue.lo = q11EdgeS000G030082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082P02.a.hi = N3.frac (1696208930645) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1696208930645 : Int) * 1099511627776 = (1696208930645 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G030082P02AtanValue.hi = q11EdgeS000G030082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082P02_exact : edge (q11EdgeS000G030082X - pinnedEdge 2) q11EdgeS000G030082Y = q11EdgeS000G030082P02 := by
  rw [q11EdgeS000G030082P02U_exact]
  exact q11EdgeS000G030082P02AtU_exact

end Li2Lean.P0.Q11Data
end
