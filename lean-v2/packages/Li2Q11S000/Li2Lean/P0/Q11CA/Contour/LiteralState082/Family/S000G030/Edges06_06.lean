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
def q11EdgeS000G030082P06U : Rat := ((11246162659198406049 : Rat) / 8004379534691005000)
def q11EdgeS000G030082P06LogArgument : Rat := ((126659908300133358244206413542279790401 : Rat) / 64070091735380189716260827910025000000)
def q11EdgeS000G030082P06AtanArgument : Rat := ((11246162659198406049 : Rat) / 428641742000000000)
theorem q11EdgeS000G030082P06U_exact : q11EdgeS000G030082X - pinnedEdge 6 = q11EdgeS000G030082P06U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 32 - (32 : Int) * 8004379534691005000) * (8004379534691005000 : Int) = (11246162659198406049 : Int) * 8004379534691005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G030082X - pinnedEdge 6) = N3.frac (11246162659198406049) (8004379534691005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082P06U = N3.frac (11246162659198406049) (8004379534691005000) := rfl
  have hInt9 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11246162659198406049 : Int) * 8004379534691005000 = (11246162659198406049 : Int) * 8004379534691005000 := rfl
  have hBridge12 : (q11EdgeS000G030082X - pinnedEdge 6) = q11EdgeS000G030082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082P06LogArgument_exact : q11EdgeS000G030082P06U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082P06LogArgument := by
  have hBridge1 : q11EdgeS000G030082P06U = N3.frac (11246162659198406049) (8004379534691005000) := rfl
  have hInt2 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11246162659198406049 : Int) * (11246162659198406049 : Int) * (64070091735380189716260827910025000000 : Int) = (126476174557148563680206413542279790401 : Int) * 8004379534691005000 * 8004379534691005000 := rfl
  have hBridge6 : (q11EdgeS000G030082P06U * q11EdgeS000G030082P06U) = N3.frac (126476174557148563680206413542279790401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06U ^ 2) = (q11EdgeS000G030082P06U * q11EdgeS000G030082P06U) := pow_two q11EdgeS000G030082P06U
  have hBridge8 : (q11EdgeS000G030082P06U ^ 2) = N3.frac (126476174557148563680206413542279790401) (64070091735380189716260827910025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((126476174557148563680206413542279790401 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 64070091735380189716260827910025000000) * (64070091735380189716260827910025000000 : Int) = (126659908300133358244206413542279790401 : Int) * 64070091735380189716260827910025000000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082P06U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (126659908300133358244206413542279790401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082P06LogArgument = N3.frac (126659908300133358244206413542279790401) (64070091735380189716260827910025000000) := rfl
  have hInt23 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126659908300133358244206413542279790401 : Int) * 64070091735380189716260827910025000000 = (126659908300133358244206413542279790401 : Int) * 64070091735380189716260827910025000000 := rfl
  have hBridge26 : ((q11EdgeS000G030082P06U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082P06AtanArgument_exact : q11EdgeS000G030082P06U / q11EdgeS000G030082Y = q11EdgeS000G030082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G030082P06U = N3.frac (11246162659198406049) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11246162659198406049 : Int) * 1600875906938201 * (428641742000000000 : Int) = (11246162659198406049 : Int) * 8004379534691005000 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082P06U / q11EdgeS000G030082Y) = N3.frac (11246162659198406049) (428641742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082P06AtanArgument = N3.frac (11246162659198406049) (428641742000000000) := rfl
  have hInt10 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11246162659198406049 : Int) * 428641742000000000 = (11246162659198406049 : Int) * 428641742000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082P06U / q11EdgeS000G030082Y) = q11EdgeS000G030082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082P06LogK : Int := 1
def q11EdgeS000G030082P06LogDown : Rat := ((1086810071415 : Rat) / 1099511627776)
def q11EdgeS000G030082P06LogUp : Rat := ((135851258927 : Rat) / 137438953472)
def q11EdgeS000G030082P06LogY : Rat := ((-12701556361 : Rat) / 2186321699191)
theorem q11EdgeS000G030082P06LogK_exact : logRed q11EdgeS000G030082P06LogArgument = q11EdgeS000G030082P06LogK := by
  have hBridge1 : q11EdgeS000G030082P06LogArgument = N3.frac (126659908300133358244206413542279790401) (64070091735380189716260827910025000000) := rfl
  have hInt2 : (64070091735380189716260827910025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22401279058630802208910108748886630399 : Int) * 126659908300133358244206413542279790401 + (44284999045897470734398003857575721235 : Int) * 64070091735380189716260827910025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082P06LogArgument.num = (126659908300133358244206413542279790401 : Int) ∧ q11EdgeS000G030082P06LogArgument.den = (64070091735380189716260827910025000000 : Nat) := N3.canonical hInt2 (-22401279058630802208910108748886630399) (44284999045897470734398003857575721235) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 126659908300133358244206413542279790401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (126659908300133358244206413542279790401 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 126659908300133358244206413542279790401 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64070091735380189716260827910025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64070091735380189716260827910025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64070091735380189716260827910025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (128140183470760379432521655820050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126659908300133358244206413542279790401 : Int) * 1 * (128140183470760379432521655820050000000 : Int) = (126659908300133358244206413542279790401 : Int) * 64070091735380189716260827910025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082P06LogArgument / pow2z (1 : Int)) = N3.frac (126659908300133358244206413542279790401) (128140183470760379432521655820050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (128140183470760379432521655820050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128140183470760379432521655820049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (126659908300133358244206413542279790401 : Int) * 3 ≤ (4 : Int) * 128140183470760379432521655820050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132581008982641442997467382653360628797 rfl
  have hBridge42 : (q11EdgeS000G030082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (128140183470760379432521655820050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128140183470760379432521655820049999999 rfl
  have hInt45 : (2 : Int) * 128140183470760379432521655820050000000 ≤ (126659908300133358244206413542279790401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123699357958879315867575928986739371203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 125 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G030082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 126659908300133358244206413542279790401 : Int) - (Nat.log2 64070091735380189716260827910025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G030082P06LogDown_exact : rdn (q11EdgeS000G030082P06LogArgument / pow2z q11EdgeS000G030082P06LogK) = q11EdgeS000G030082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G030082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P06LogArgument = N3.frac (126659908300133358244206413542279790401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128140183470760379432521655820050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126659908300133358244206413542279790401 : Int) * 1 * (128140183470760379432521655820050000000 : Int) = (126659908300133358244206413542279790401 : Int) * 64070091735380189716260827910025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P06LogArgument / pow2z q11EdgeS000G030082P06LogK) = N3.frac (126659908300133358244206413542279790401) (128140183470760379432521655820050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (128140183470760379432521655820050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086810071415 : Int) * 128140183470760379432521655820050000000 ≤ (126659908300133358244206413542279790401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50231345553385139888471652960859778176 rfl
  have hInt18 : (126659908300133358244206413542279790401 : Int) * 1099511627776 < ((1086810071415 : Int)+1) * 128140183470760379432521655820050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77908837917375239544050002859190221823 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082P06LogArgument / pow2z q11EdgeS000G030082P06LogK)) = N3.frac (1086810071415) 1099511627776 := root129_rdn_cert (1086810071415 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P06LogDown = N3.frac (1086810071415) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086810071415 : Int) * 1099511627776 = (1086810071415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082P06LogArgument / pow2z q11EdgeS000G030082P06LogK)) = q11EdgeS000G030082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P06LogUp_exact : rup (q11EdgeS000G030082P06LogArgument / pow2z q11EdgeS000G030082P06LogK) = q11EdgeS000G030082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G030082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P06LogArgument = N3.frac (126659908300133358244206413542279790401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128140183470760379432521655820050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126659908300133358244206413542279790401 : Int) * 1 * (128140183470760379432521655820050000000 : Int) = (126659908300133358244206413542279790401 : Int) * 64070091735380189716260827910025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P06LogArgument / pow2z q11EdgeS000G030082P06LogK) = N3.frac (126659908300133358244206413542279790401) (128140183470760379432521655820050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (128140183470760379432521655820050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086810071416 : Int)-1) * 128140183470760379432521655820050000000 < (126659908300133358244206413542279790401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50231345553385139888471652960859778175 rfl
  have hInt18 : (126659908300133358244206413542279790401 : Int) * 1099511627776 ≤ (1086810071416 : Int) * 128140183470760379432521655820050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77908837917375239544050002859190221824 rfl
  have hBridge19 : (rup (q11EdgeS000G030082P06LogArgument / pow2z q11EdgeS000G030082P06LogK)) = N3.frac (1086810071416) 1099511627776 := root129_rup_cert (1086810071416 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P06LogUp = N3.frac (135851258927) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086810071416 : Int) * 137438953472 = (135851258927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082P06LogArgument / pow2z q11EdgeS000G030082P06LogK)) = q11EdgeS000G030082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P06LogY_exact : logCoordinate q11EdgeS000G030082P06LogDown = q11EdgeS000G030082P06LogY := by
  have hBridge1 : q11EdgeS000G030082P06LogDown = N3.frac (1086810071415) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086810071415 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12701556361 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082P06LogDown - (1 : Rat)) = N3.frac (-12701556361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086810071415 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186321699191 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082P06LogDown + (1 : Rat)) = N3.frac (2186321699191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12701556361 : Int) * 1099511627776 * (2186321699191 : Int) = (-12701556361 : Int) * 1099511627776 * (2186321699191 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082P06LogDown - (1 : Rat)) / (q11EdgeS000G030082P06LogDown + (1 : Rat))) = N3.frac (-12701556361) (2186321699191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082P06LogDown = ((q11EdgeS000G030082P06LogDown - (1 : Rat)) / (q11EdgeS000G030082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082P06LogDown = N3.frac (-12701556361) (2186321699191) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt23 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12701556361 : Int) * 2186321699191 = (-12701556361 : Int) * 2186321699191 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082P06LogDown = q11EdgeS000G030082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082P06LogH0 : Rat := ((1235238264683825115367097857664859239226761016493095247829007307571817704680075262915244285932184550635238740858187789557486964 : Rat) / 1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495)
def q11EdgeS000G030082P06LogH1 : Rat := ((86140077934661524033368554690690732032740916350625771556078071433828017360099264413928382013881273989 : Rat) / 258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895)
def q11EdgeS000G030082P06LogH2 : Rat := ((10812597972522987577940948677439004143992238762192663456020208045330237270944 : Rat) / 54061686519674444101050574853767406435055625264981774117882771069959634487295)
def q11EdgeS000G030082P06LogH3 : Rat := ((323150487885539684704532310433196053778670137614457 : Rat) / 2261994034578827318257543105038376767627238469756739)
def q11EdgeS000G030082P06LogH4 : Rat := ((52581480261693561326660180 : Rat) / 473220254662988727515393619)
def q11EdgeS000G030082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P06LogP1 : Rat := ((161329533991659562321 : Rat) / 4780002572353421490054481)
def q11EdgeS000G030082P06LogP2 : Rat := ((26027218537966038151851339728677282907041 : Rat) / 22848424591705326447045889949882593612396348179361)
def q11EdgeS000G030082P06LogP3 : Rat := ((4198959037829143848690778639079140050299400201704772589202161 : Rat) / 109215528322574634547576918896499810979910354070670250743197517313049766641)
def q11EdgeS000G030082P06LogP4 : Rat := ((677416104823042992556562050219860208454314793482101894718559380585865907847375681 : Rat) / 522050506322844713556229427869656797512281989886872951920449385576851073571798789563146779426368321)
def q11EdgeS000G030082P06LogP5 : Rat := ((109287224509546731646088102801498978312722253605068574561777019766418430141066804626010860088919315601 : Rat) / 2495402763121603860983695965177688678884789679873716465368230607652618143947892659683785535598426212727079848986546262496401)
def q11EdgeS000G030082P06LogP6 : Rat := ((17631257001367049482553690692077589767108339909136100643066233286171208214813697799554793474525639268559439983770527069921 : Rat) / 11928031626779102167095703489291613115754916349001860903570805343245811017374713425839036562102806408811536965727062110203168128041417187984556422881)
theorem q11EdgeS000G030082P06LogH6_exact : hsum (q11EdgeS000G030082P06LogY ^ 2) 6 0 = q11EdgeS000G030082P06LogH6 := by
  have hBridge1 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt2 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge6 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge8 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082P06LogH5_exact : hsum (q11EdgeS000G030082P06LogY ^ 2) 5 1 = q11EdgeS000G030082P06LogH5 := by
  have hBridge1 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt2 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge6 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge8 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (161329533991659562321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4780002572353421490054481 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH6)) = q11EdgeS000G030082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P06LogY ^ 2) 5 0 q11EdgeS000G030082P06LogH6 q11EdgeS000G030082P06LogH5 q11EdgeS000G030082P06LogH6_exact hBridge32
theorem q11EdgeS000G030082P06LogH4_exact : hsum (q11EdgeS000G030082P06LogY ^ 2) 4 2 = q11EdgeS000G030082P06LogH4 := by
  have hBridge1 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt2 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge6 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge8 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P06LogH4 = N3.frac (52581480261693561326660180) (473220254662988727515393619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52580028295887636390599291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (161329533991659562321 : Int) * (1 : Int) * (52580028295887636390599291 : Int) = (161329533991659562321 : Int) * 4780002572353421490054481 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH5) = N3.frac (161329533991659562321) (52580028295887636390599291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52580028295887636390599291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473220254662988727515393619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52580028295887636390599291 + (161329533991659562321 : Int) * 9) * (473220254662988727515393619 : Int) = (52581480261693561326660180 : Int) * 9 * 52580028295887636390599291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH5)) = N3.frac (52581480261693561326660180) (473220254662988727515393619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473220254662988727515393619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473220254662988727515393619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52581480261693561326660180 : Int) * 473220254662988727515393619 = (52581480261693561326660180 : Int) * 473220254662988727515393619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH5)) = q11EdgeS000G030082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P06LogY ^ 2) 4 1 q11EdgeS000G030082P06LogH5 q11EdgeS000G030082P06LogH4 q11EdgeS000G030082P06LogH5_exact hBridge32
theorem q11EdgeS000G030082P06LogH3_exact : hsum (q11EdgeS000G030082P06LogY ^ 2) 3 3 = q11EdgeS000G030082P06LogH3 := by
  have hBridge1 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt2 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge6 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge8 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P06LogH3 = N3.frac (323150487885539684704532310433196053778670137614457) (2261994034578827318257543105038376767627238469756739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P06LogH4 = N3.frac (52581480261693561326660180) (473220254662988727515393619) := rfl
  have hInt19 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473220254662988727515393619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2261994034578827318257543105038376767627238469756739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (161329533991659562321 : Int) * (52581480261693561326660180 : Int) * (2261994034578827318257543105038376767627238469756739 : Int) = (8482945707210667740438284856515546207499077780 : Int) * 4780002572353421490054481 * 473220254662988727515393619 := rfl
  have hBridge23 : ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH4) = N3.frac (8482945707210667740438284856515546207499077780) (2261994034578827318257543105038376767627238469756739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2261994034578827318257543105038376767627238469756739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2261994034578827318257543105038376767627238469756739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2261994034578827318257543105038376767627238469756739 + (8482945707210667740438284856515546207499077780 : Int) * 7) * (2261994034578827318257543105038376767627238469756739 : Int) = (323150487885539684704532310433196053778670137614457 : Int) * 7 * 2261994034578827318257543105038376767627238469756739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH4)) = N3.frac (323150487885539684704532310433196053778670137614457) (2261994034578827318257543105038376767627238469756739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2261994034578827318257543105038376767627238469756739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2261994034578827318257543105038376767627238469756739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323150487885539684704532310433196053778670137614457 : Int) * 2261994034578827318257543105038376767627238469756739 = (323150487885539684704532310433196053778670137614457 : Int) * 2261994034578827318257543105038376767627238469756739 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH4)) = q11EdgeS000G030082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P06LogY ^ 2) 3 2 q11EdgeS000G030082P06LogH4 q11EdgeS000G030082P06LogH3 q11EdgeS000G030082P06LogH4_exact hBridge32
theorem q11EdgeS000G030082P06LogH2_exact : hsum (q11EdgeS000G030082P06LogY ^ 2) 2 4 = q11EdgeS000G030082P06LogH2 := by
  have hBridge1 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt2 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge6 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge8 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P06LogH2 = N3.frac (10812597972522987577940948677439004143992238762192663456020208045330237270944) (54061686519674444101050574853767406435055625264981774117882771069959634487295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P06LogH3 = N3.frac (323150487885539684704532310433196053778670137614457) (2261994034578827318257543105038376767627238469756739) := rfl
  have hInt19 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2261994034578827318257543105038376767627238469756739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10812337303934888820210114970753481287011125052996354823576554213991926897459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (161329533991659562321 : Int) * (323150487885539684704532310433196053778670137614457 : Int) * (10812337303934888820210114970753481287011125052996354823576554213991926897459 : Int) = (52133717619751546166741337104571396222741839261726488730766267662074697 : Int) * 4780002572353421490054481 * 2261994034578827318257543105038376767627238469756739 := rfl
  have hBridge23 : ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH3) = N3.frac (52133717619751546166741337104571396222741839261726488730766267662074697) (10812337303934888820210114970753481287011125052996354823576554213991926897459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10812337303934888820210114970753481287011125052996354823576554213991926897459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54061686519674444101050574853767406435055625264981774117882771069959634487295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10812337303934888820210114970753481287011125052996354823576554213991926897459 + (52133717619751546166741337104571396222741839261726488730766267662074697 : Int) * 5) * (54061686519674444101050574853767406435055625264981774117882771069959634487295 : Int) = (10812597972522987577940948677439004143992238762192663456020208045330237270944 : Int) * 5 * 10812337303934888820210114970753481287011125052996354823576554213991926897459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH3)) = N3.frac (10812597972522987577940948677439004143992238762192663456020208045330237270944) (54061686519674444101050574853767406435055625264981774117882771069959634487295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54061686519674444101050574853767406435055625264981774117882771069959634487295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54061686519674444101050574853767406435055625264981774117882771069959634487295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10812597972522987577940948677439004143992238762192663456020208045330237270944 : Int) * 54061686519674444101050574853767406435055625264981774117882771069959634487295 = (10812597972522987577940948677439004143992238762192663456020208045330237270944 : Int) * 54061686519674444101050574853767406435055625264981774117882771069959634487295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH3)) = q11EdgeS000G030082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P06LogY ^ 2) 2 3 q11EdgeS000G030082P06LogH3 q11EdgeS000G030082P06LogH2 q11EdgeS000G030082P06LogH3_exact hBridge32
theorem q11EdgeS000G030082P06LogH1_exact : hsum (q11EdgeS000G030082P06LogY ^ 2) 1 5 = q11EdgeS000G030082P06LogH1 := by
  have hBridge1 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt2 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge6 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge8 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P06LogH1 = N3.frac (86140077934661524033368554690690732032740916350625771556078071433828017360099264413928382013881273989) (258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P06LogH2 = N3.frac (10812597972522987577940948677439004143992238762192663456020208045330237270944) (54061686519674444101050574853767406435055625264981774117882771069959634487295) := rfl
  have hInt19 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54061686519674444101050574853767406435055625264981774117882771069959634487295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (161329533991659562321 : Int) * (10812597972522987577940948677439004143992238762192663456020208045330237270944 : Int) * (258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 : Int) = (1744391392146296590699092197360443214388019291734489203922813647590220752464136009163408530501024 : Int) * 4780002572353421490054481 * 54061686519674444101050574853767406435055625264981774117882771069959634487295 := rfl
  have hBridge23 : ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH2) = N3.frac (1744391392146296590699092197360443214388019291734489203922813647590220752464136009163408530501024) (258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 + (1744391392146296590699092197360443214388019291734489203922813647590220752464136009163408530501024 : Int) * 3) * (258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 : Int) = (86140077934661524033368554690690732032740916350625771556078071433828017360099264413928382013881273989 : Int) * 3 * 258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH2)) = N3.frac (86140077934661524033368554690690732032740916350625771556078071433828017360099264413928382013881273989) (258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86140077934661524033368554690690732032740916350625771556078071433828017360099264413928382013881273989 : Int) * 258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 = (86140077934661524033368554690690732032740916350625771556078071433828017360099264413928382013881273989 : Int) * 258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH2)) = q11EdgeS000G030082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P06LogY ^ 2) 1 4 q11EdgeS000G030082P06LogH2 q11EdgeS000G030082P06LogH1 q11EdgeS000G030082P06LogH2_exact hBridge32
theorem q11EdgeS000G030082P06LogH0_exact : hsum (q11EdgeS000G030082P06LogY ^ 2) 0 6 = q11EdgeS000G030082P06LogH0 := by
  have hBridge1 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt2 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge6 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge8 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P06LogH0 = N3.frac (1235238264683825115367097857664859239226761016493095247829007307571817704680075262915244285932184550635238740858187789557486964) (1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P06LogH1 = N3.frac (86140077934661524033368554690690732032740916350625771556078071433828017360099264413928382013881273989) (258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895) := rfl
  have hInt19 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (161329533991659562321 : Int) * (86140077934661524033368554690690732032740916350625771556078071433828017360099264413928382013881273989 : Int) * (1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 : Int) = (13896938631204180168354901903343178790124955605597471733156783771723425868396371770445810963575335334215609847389621768469 : Int) * 4780002572353421490054481 * 258415000629808133210333566795480114768579584994002111200622445860541281418040400833757655816052318895 := rfl
  have hBridge23 : ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH1) = N3.frac (13896938631204180168354901903343178790124955605597471733156783771723425868396371770445810963575335334215609847389621768469) (1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 + (13896938631204180168354901903343178790124955605597471733156783771723425868396371770445810963575335334215609847389621768469 : Int) * 1) * (1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 : Int) = (1235238264683825115367097857664859239226761016493095247829007307571817704680075262915244285932184550635238740858187789557486964 : Int) * 1 * 1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH1)) = N3.frac (1235238264683825115367097857664859239226761016493095247829007307571817704680075262915244285932184550635238740858187789557486964) (1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1235238264683825115367097857664859239226761016493095247829007307571817704680075262915244285932184550635238740858187789557486964 : Int) * 1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 = (1235238264683825115367097857664859239226761016493095247829007307571817704680075262915244285932184550635238740858187789557486964 : Int) * 1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P06LogY ^ 2) * q11EdgeS000G030082P06LogH1)) = q11EdgeS000G030082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P06LogY ^ 2) 0 5 q11EdgeS000G030082P06LogH1 q11EdgeS000G030082P06LogH0 q11EdgeS000G030082P06LogH1_exact hBridge32
theorem q11EdgeS000G030082P06LogP0_exact : (q11EdgeS000G030082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P06LogP0 := by
  have hBridge1 : q11EdgeS000G030082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082P06LogP1_exact : (q11EdgeS000G030082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P06LogP1 := by
  have hBridge1 : q11EdgeS000G030082P06LogP1 = N3.frac (161329533991659562321) (4780002572353421490054481) := rfl
  have hBridge2 : q11EdgeS000G030082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt4 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge8 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge10 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (161329533991659562321 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 1 * 4780002572353421490054481 := rfl
  have hBridge15 : (q11EdgeS000G030082P06LogP0 * (q11EdgeS000G030082P06LogY ^ 2)) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161329533991659562321 : Int) * 4780002572353421490054481 = (161329533991659562321 : Int) * 4780002572353421490054481 := rfl
  have hBridge19 : (q11EdgeS000G030082P06LogP0 * (q11EdgeS000G030082P06LogY ^ 2)) = q11EdgeS000G030082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P06LogY ^ 2) 0 q11EdgeS000G030082P06LogP0 q11EdgeS000G030082P06LogP1 q11EdgeS000G030082P06LogP0_exact hBridge19
theorem q11EdgeS000G030082P06LogP2_exact : (q11EdgeS000G030082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P06LogP2 := by
  have hBridge1 : q11EdgeS000G030082P06LogP2 = N3.frac (26027218537966038151851339728677282907041) (22848424591705326447045889949882593612396348179361) := rfl
  have hBridge2 : q11EdgeS000G030082P06LogP1 = N3.frac (161329533991659562321) (4780002572353421490054481) := rfl
  have hBridge3 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt4 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge8 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge10 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge9.trans hBridge8
  have hInt11 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22848424591705326447045889949882593612396348179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161329533991659562321 : Int) * (161329533991659562321 : Int) * (22848424591705326447045889949882593612396348179361 : Int) = (26027218537966038151851339728677282907041 : Int) * 4780002572353421490054481 * 4780002572353421490054481 := rfl
  have hBridge15 : (q11EdgeS000G030082P06LogP1 * (q11EdgeS000G030082P06LogY ^ 2)) = N3.frac (26027218537966038151851339728677282907041) (22848424591705326447045889949882593612396348179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22848424591705326447045889949882593612396348179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22848424591705326447045889949882593612396348179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26027218537966038151851339728677282907041 : Int) * 22848424591705326447045889949882593612396348179361 = (26027218537966038151851339728677282907041 : Int) * 22848424591705326447045889949882593612396348179361 := rfl
  have hBridge19 : (q11EdgeS000G030082P06LogP1 * (q11EdgeS000G030082P06LogY ^ 2)) = q11EdgeS000G030082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P06LogY ^ 2) 1 q11EdgeS000G030082P06LogP1 q11EdgeS000G030082P06LogP2 q11EdgeS000G030082P06LogP1_exact hBridge19
theorem q11EdgeS000G030082P06LogP3_exact : (q11EdgeS000G030082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P06LogP3 := by
  have hBridge1 : q11EdgeS000G030082P06LogP3 = N3.frac (4198959037829143848690778639079140050299400201704772589202161) (109215528322574634547576918896499810979910354070670250743197517313049766641) := rfl
  have hBridge2 : q11EdgeS000G030082P06LogP2 = N3.frac (26027218537966038151851339728677282907041) (22848424591705326447045889949882593612396348179361) := rfl
  have hBridge3 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt4 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge8 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge10 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge9.trans hBridge8
  have hInt11 : (22848424591705326447045889949882593612396348179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109215528322574634547576918896499810979910354070670250743197517313049766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26027218537966038151851339728677282907041 : Int) * (161329533991659562321 : Int) * (109215528322574634547576918896499810979910354070670250743197517313049766641 : Int) = (4198959037829143848690778639079140050299400201704772589202161 : Int) * 22848424591705326447045889949882593612396348179361 * 4780002572353421490054481 := rfl
  have hBridge15 : (q11EdgeS000G030082P06LogP2 * (q11EdgeS000G030082P06LogY ^ 2)) = N3.frac (4198959037829143848690778639079140050299400201704772589202161) (109215528322574634547576918896499810979910354070670250743197517313049766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109215528322574634547576918896499810979910354070670250743197517313049766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109215528322574634547576918896499810979910354070670250743197517313049766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4198959037829143848690778639079140050299400201704772589202161 : Int) * 109215528322574634547576918896499810979910354070670250743197517313049766641 = (4198959037829143848690778639079140050299400201704772589202161 : Int) * 109215528322574634547576918896499810979910354070670250743197517313049766641 := rfl
  have hBridge19 : (q11EdgeS000G030082P06LogP2 * (q11EdgeS000G030082P06LogY ^ 2)) = q11EdgeS000G030082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P06LogY ^ 2) 2 q11EdgeS000G030082P06LogP2 q11EdgeS000G030082P06LogP3 q11EdgeS000G030082P06LogP2_exact hBridge19
theorem q11EdgeS000G030082P06LogP4_exact : (q11EdgeS000G030082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P06LogP4 := by
  have hBridge1 : q11EdgeS000G030082P06LogP4 = N3.frac (677416104823042992556562050219860208454314793482101894718559380585865907847375681) (522050506322844713556229427869656797512281989886872951920449385576851073571798789563146779426368321) := rfl
  have hBridge2 : q11EdgeS000G030082P06LogP3 = N3.frac (4198959037829143848690778639079140050299400201704772589202161) (109215528322574634547576918896499810979910354070670250743197517313049766641) := rfl
  have hBridge3 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt4 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge8 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge10 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge9.trans hBridge8
  have hInt11 : (109215528322574634547576918896499810979910354070670250743197517313049766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522050506322844713556229427869656797512281989886872951920449385576851073571798789563146779426368321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4198959037829143848690778639079140050299400201704772589202161 : Int) * (161329533991659562321 : Int) * (522050506322844713556229427869656797512281989886872951920449385576851073571798789563146779426368321 : Int) = (677416104823042992556562050219860208454314793482101894718559380585865907847375681 : Int) * 109215528322574634547576918896499810979910354070670250743197517313049766641 * 4780002572353421490054481 := rfl
  have hBridge15 : (q11EdgeS000G030082P06LogP3 * (q11EdgeS000G030082P06LogY ^ 2)) = N3.frac (677416104823042992556562050219860208454314793482101894718559380585865907847375681) (522050506322844713556229427869656797512281989886872951920449385576851073571798789563146779426368321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522050506322844713556229427869656797512281989886872951920449385576851073571798789563146779426368321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522050506322844713556229427869656797512281989886872951920449385576851073571798789563146779426368321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (677416104823042992556562050219860208454314793482101894718559380585865907847375681 : Int) * 522050506322844713556229427869656797512281989886872951920449385576851073571798789563146779426368321 = (677416104823042992556562050219860208454314793482101894718559380585865907847375681 : Int) * 522050506322844713556229427869656797512281989886872951920449385576851073571798789563146779426368321 := rfl
  have hBridge19 : (q11EdgeS000G030082P06LogP3 * (q11EdgeS000G030082P06LogY ^ 2)) = q11EdgeS000G030082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P06LogY ^ 2) 3 q11EdgeS000G030082P06LogP3 q11EdgeS000G030082P06LogP4 q11EdgeS000G030082P06LogP3_exact hBridge19
theorem q11EdgeS000G030082P06LogP5_exact : (q11EdgeS000G030082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P06LogP5 := by
  have hBridge1 : q11EdgeS000G030082P06LogP5 = N3.frac (109287224509546731646088102801498978312722253605068574561777019766418430141066804626010860088919315601) (2495402763121603860983695965177688678884789679873716465368230607652618143947892659683785535598426212727079848986546262496401) := rfl
  have hBridge2 : q11EdgeS000G030082P06LogP4 = N3.frac (677416104823042992556562050219860208454314793482101894718559380585865907847375681) (522050506322844713556229427869656797512281989886872951920449385576851073571798789563146779426368321) := rfl
  have hBridge3 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt4 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge8 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge10 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge9.trans hBridge8
  have hInt11 : (522050506322844713556229427869656797512281989886872951920449385576851073571798789563146779426368321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2495402763121603860983695965177688678884789679873716465368230607652618143947892659683785535598426212727079848986546262496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (677416104823042992556562050219860208454314793482101894718559380585865907847375681 : Int) * (161329533991659562321 : Int) * (2495402763121603860983695965177688678884789679873716465368230607652618143947892659683785535598426212727079848986546262496401 : Int) = (109287224509546731646088102801498978312722253605068574561777019766418430141066804626010860088919315601 : Int) * 522050506322844713556229427869656797512281989886872951920449385576851073571798789563146779426368321 * 4780002572353421490054481 := rfl
  have hBridge15 : (q11EdgeS000G030082P06LogP4 * (q11EdgeS000G030082P06LogY ^ 2)) = N3.frac (109287224509546731646088102801498978312722253605068574561777019766418430141066804626010860088919315601) (2495402763121603860983695965177688678884789679873716465368230607652618143947892659683785535598426212727079848986546262496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2495402763121603860983695965177688678884789679873716465368230607652618143947892659683785535598426212727079848986546262496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2495402763121603860983695965177688678884789679873716465368230607652618143947892659683785535598426212727079848986546262496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109287224509546731646088102801498978312722253605068574561777019766418430141066804626010860088919315601 : Int) * 2495402763121603860983695965177688678884789679873716465368230607652618143947892659683785535598426212727079848986546262496401 = (109287224509546731646088102801498978312722253605068574561777019766418430141066804626010860088919315601 : Int) * 2495402763121603860983695965177688678884789679873716465368230607652618143947892659683785535598426212727079848986546262496401 := rfl
  have hBridge19 : (q11EdgeS000G030082P06LogP4 * (q11EdgeS000G030082P06LogY ^ 2)) = q11EdgeS000G030082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P06LogY ^ 2) 4 q11EdgeS000G030082P06LogP4 q11EdgeS000G030082P06LogP5 q11EdgeS000G030082P06LogP4_exact hBridge19
theorem q11EdgeS000G030082P06LogP6_exact : (q11EdgeS000G030082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P06LogP6 := by
  have hBridge1 : q11EdgeS000G030082P06LogP6 = N3.frac (17631257001367049482553690692077589767108339909136100643066233286171208214813697799554793474525639268559439983770527069921) (11928031626779102167095703489291613115754916349001860903570805343245811017374713425839036562102806408811536965727062110203168128041417187984556422881) := rfl
  have hBridge2 : q11EdgeS000G030082P06LogP5 = N3.frac (109287224509546731646088102801498978312722253605068574561777019766418430141066804626010860088919315601) (2495402763121603860983695965177688678884789679873716465368230607652618143947892659683785535598426212727079848986546262496401) := rfl
  have hBridge3 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hInt4 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge8 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge10 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge9.trans hBridge8
  have hInt11 : (2495402763121603860983695965177688678884789679873716465368230607652618143947892659683785535598426212727079848986546262496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11928031626779102167095703489291613115754916349001860903570805343245811017374713425839036562102806408811536965727062110203168128041417187984556422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109287224509546731646088102801498978312722253605068574561777019766418430141066804626010860088919315601 : Int) * (161329533991659562321 : Int) * (11928031626779102167095703489291613115754916349001860903570805343245811017374713425839036562102806408811536965727062110203168128041417187984556422881 : Int) = (17631257001367049482553690692077589767108339909136100643066233286171208214813697799554793474525639268559439983770527069921 : Int) * 2495402763121603860983695965177688678884789679873716465368230607652618143947892659683785535598426212727079848986546262496401 * 4780002572353421490054481 := rfl
  have hBridge15 : (q11EdgeS000G030082P06LogP5 * (q11EdgeS000G030082P06LogY ^ 2)) = N3.frac (17631257001367049482553690692077589767108339909136100643066233286171208214813697799554793474525639268559439983770527069921) (11928031626779102167095703489291613115754916349001860903570805343245811017374713425839036562102806408811536965727062110203168128041417187984556422881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11928031626779102167095703489291613115754916349001860903570805343245811017374713425839036562102806408811536965727062110203168128041417187984556422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11928031626779102167095703489291613115754916349001860903570805343245811017374713425839036562102806408811536965727062110203168128041417187984556422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17631257001367049482553690692077589767108339909136100643066233286171208214813697799554793474525639268559439983770527069921 : Int) * 11928031626779102167095703489291613115754916349001860903570805343245811017374713425839036562102806408811536965727062110203168128041417187984556422881 = (17631257001367049482553690692077589767108339909136100643066233286171208214813697799554793474525639268559439983770527069921 : Int) * 11928031626779102167095703489291613115754916349001860903570805343245811017374713425839036562102806408811536965727062110203168128041417187984556422881 := rfl
  have hBridge19 : (q11EdgeS000G030082P06LogP5 * (q11EdgeS000G030082P06LogY ^ 2)) = q11EdgeS000G030082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P06LogY ^ 2) 5 q11EdgeS000G030082P06LogP5 q11EdgeS000G030082P06LogP6 q11EdgeS000G030082P06LogP5_exact hBridge19
def q11EdgeS000G030082P06LogPositive : QI := ⟨((749347894303 : Rat) / 1099511627776), ((749347894305 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082P06LogPositive_exact : logPos q11EdgeS000G030082P06LogArgument q11EdgeS000G030082P06LogK = q11EdgeS000G030082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082P06LogArgument q11EdgeS000G030082P06LogK q11EdgeS000G030082P06LogDown q11EdgeS000G030082P06LogUp q11EdgeS000G030082P06LogY q11EdgeS000G030082P06LogH0 q11EdgeS000G030082P06LogP6 q11EdgeS000G030082P06LogPositive
    q11EdgeS000G030082P06LogDown_exact q11EdgeS000G030082P06LogUp_exact q11EdgeS000G030082P06LogY_exact q11EdgeS000G030082P06LogH0_exact q11EdgeS000G030082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P06LogDown = N3.frac (1086810071415) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082P06LogUp = N3.frac (135851258927) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G030082P06LogY = N3.frac (-12701556361) (2186321699191) := rfl
  have hBridge7 : q11EdgeS000G030082P06LogH0 = N3.frac (1235238264683825115367097857664859239226761016493095247829007307571817704680075262915244285932184550635238740858187789557486964) (1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495) := rfl
  have hBridge8 : q11EdgeS000G030082P06LogP6 = N3.frac (17631257001367049482553690692077589767108339909136100643066233286171208214813697799554793474525639268559439983770527069921) (11928031626779102167095703489291613115754916349001860903570805343245811017374713425839036562102806408811536965727062110203168128041417187984556422881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086810071415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086810071414 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186321699191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186321699190 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12701556361 : Int) * 1 < (0 : Int) * 2186321699191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12701556360 rfl
  have hBridge16 : q11EdgeS000G030082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G030082P06LogY) = N3.frac (12701556361) (2186321699191) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12701556361) (2186321699191))
  have hInt18 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12701556361 : Int) * (1235238264683825115367097857664859239226761016493095247829007307571817704680075262915244285932184550635238740858187789557486964 : Int) * (2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545 : Int) = (-15689448438145440547902520644132565476170287110464699857641399207804304631211629425639868463850841493746943219700945717386427922768778004 : Int) * 2186321699191 * 1235224367745193911186929502762955896047970891537489650357274150788045981254206866543473840121220975299904525248340399935718495 := rfl
  have hBridge22 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogH0) = N3.frac (-15689448438145440547902520644132565476170287110464699857641399207804304631211629425639868463850841493746943219700945717386427922768778004) (2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15689448438145440547902520644132565476170287110464699857641399207804304631211629425639868463850841493746943219700945717386427922768778004 : Int) * (2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545 : Int) = (-31378896876290881095805041288265130952340574220929399715282798415608609262423258851279736927701682987493886439401891434772855845537556008 : Int) * 1 * 2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogH0)) = N3.frac (-31378896876290881095805041288265130952340574220929399715282798415608609262423258851279736927701682987493886439401891434772855845537556008) (2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11928031626779102167095703489291613115754916349001860903570805343245811017374713425839036562102806408811536965727062110203168128041417187984556422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26078514374263674588374068862223547260142670484861814507515953737425483538699551881137083181314982703742564093792698763511784639930965881258108467139600671589271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12701556361 : Int) * (17631257001367049482553690692077589767108339909136100643066233286171208214813697799554793474525639268559439983770527069921 : Int) * (26078514374263674588374068862223547260142670484861814507515953737425483538699551881137083181314982703742564093792698763511784639930965881258108467139600671589271 : Int) = (223944404518139433050931588533984602611963443349037801137674105940277843035922377715866890024402424909162542232458274869277769317481 : Int) * 2186321699191 * 11928031626779102167095703489291613115754916349001860903570805343245811017374713425839036562102806408811536965727062110203168128041417187984556422881 := rfl
  have hBridge32 : ((-q11EdgeS000G030082P06LogY) * q11EdgeS000G030082P06LogP6) = N3.frac (223944404518139433050931588533984602611963443349037801137674105940277843035922377715866890024402424909162542232458274869277769317481) (26078514374263674588374068862223547260142670484861814507515953737425483538699551881137083181314982703742564093792698763511784639930965881258108467139600671589271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186321699191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12701556361 : Int) * (-12701556361 : Int) * (4780002572353421490054481 : Int) = (161329533991659562321 : Int) * 2186321699191 * 2186321699191 := rfl
  have hBridge37 : (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) = N3.frac (161329533991659562321) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G030082P06LogY ^ 2) = (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogY) := pow_two q11EdgeS000G030082P06LogY
  have hBridge39 : (q11EdgeS000G030082P06LogY ^ 2) = N3.frac (161329533991659562321) (4780002572353421490054481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4780002572353421490054481 - (161329533991659562321 : Int) * 1) * (4780002572353421490054481 : Int) = (4779841242819429830492160 : Int) * 1 * 4780002572353421490054481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G030082P06LogY ^ 2)) = N3.frac (4779841242819429830492160) (4780002572353421490054481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26078514374263674588374068862223547260142670484861814507515953737425483538699551881137083181314982703742564093792698763511784639930965881258108467139600671589271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4780002572353421490054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26077634200140855375476671196032794057481318648980215859924397337180781020489939689225169123470342189246637746764415944370031583587681686166620437640773170626560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4779841242819429830492160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (223944404518139433050931588533984602611963443349037801137674105940277843035922377715866890024402424909162542232458274869277769317481 : Int) * 4780002572353421490054481 * (26077634200140855375476671196032794057481318648980215859924397337180781020489939689225169123470342189246637746764415944370031583587681686166620437640773170626560 : Int) = (223944404518139433050931588533984602611963443349037801137674105940277843035922377715866890024402424909162542232458274869277769317481 : Int) * 26078514374263674588374068862223547260142670484861814507515953737425483538699551881137083181314982703742564093792698763511784639930965881258108467139600671589271 * (4779841242819429830492160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G030082P06LogY) * q11EdgeS000G030082P06LogP6) / ((1 : Rat) - (q11EdgeS000G030082P06LogY ^ 2))) = N3.frac (223944404518139433050931588533984602611963443349037801137674105940277843035922377715866890024402424909162542232458274869277769317481) (26077634200140855375476671196032794057481318648980215859924397337180781020489939689225169123470342189246637746764415944370031583587681686166620437640773170626560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26077634200140855375476671196032794057481318648980215859924397337180781020489939689225169123470342189246637746764415944370031583587681686166620437640773170626560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13038817100070427687738335598016397028740659324490107929962198668590390510244969844612584561735171094623318873382207972185015791793840843083310218820386585313280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (223944404518139433050931588533984602611963443349037801137674105940277843035922377715866890024402424909162542232458274869277769317481 : Int) * (13038817100070427687738335598016397028740659324490107929962198668590390510244969844612584561735171094623318873382207972185015791793840843083310218820386585313280 : Int) = (223944404518139433050931588533984602611963443349037801137674105940277843035922377715866890024402424909162542232458274869277769317481 : Int) * 1 * 26077634200140855375476671196032794057481318648980215859924397337180781020489939689225169123470342189246637746764415944370031583587681686166620437640773170626560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G030082P06LogY) * q11EdgeS000G030082P06LogP6) / ((1 : Rat) - (q11EdgeS000G030082P06LogY ^ 2)))) = N3.frac (223944404518139433050931588533984602611963443349037801137674105940277843035922377715866890024402424909162542232458274869277769317481) (13038817100070427687738335598016397028740659324490107929962198668590390510244969844612584561735171094623318873382207972185015791793840843083310218820386585313280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G030082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G030082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G030082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G030082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((135851258927 : Int) * 1099511627776 - (1086810071415 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G030082P06LogUp - q11EdgeS000G030082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086810071415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086810071415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086810071415 : Int) = (1 : Int) * 1099511627776 * (1086810071415 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G030082P06LogUp - q11EdgeS000G030082P06LogDown) / q11EdgeS000G030082P06LogDown) = N3.frac (1) (1086810071415) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13038817100070427687738335598016397028740659324490107929962198668590390510244969844612584561735171094623318873382207972185015791793840843083310218820386585313280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31378896876290881095805041288265130952340574220929399715282798415608609262423258851279736927701682987493886439401891434772855845537556008 : Int) * 13038817100070427687738335598016397028740659324490107929962198668590390510244969844612584561735171094623318873382207972185015791793840843083310218820386585313280 - (223944404518139433050931588533984602611963443349037801137674105940277843035922377715866890024402424909162542232458274869277769317481 : Int) * 2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545) * (430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240 : Int) = (-4999538181449097653287236512546283425519457939440645955450634386840364708994711024878521514998610747045111675737319446903187942759417363990604285592522460973449 : Int) * 2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545 * 13038817100070427687738335598016397028740659324490107929962198668590390510244969844612584561735171094623318873382207972185015791793840843083310218820386585313280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P06LogY) * q11EdgeS000G030082P06LogP6) / ((1 : Rat) - (q11EdgeS000G030082P06LogY ^ 2))))) = N3.frac (-4999538181449097653287236512546283425519457939440645955450634386840364708994711024878521514998610747045111675737319446903187942759417363990604285592522460973449) (430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G030082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (41034790449364100808655269120649442858547378321473461312175040823314942058380508887502221158720078098542167932664190586290886032981562406706737253291393024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4999538181449097653287236512546283425519457939440645955450634386840364708994711024878521514998610747045111675737319446903187942759417363990604285592522460973449 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240) * (41034790449364100808655269120649442858547378321473461312175040823314942058380508887502221158720078098542167932664190586290886032981562406706737253291393024000000000000000000000 : Int) = (27966356189090856255833096645885621455683078601670025146538813338861673959236039936126624332561055893317876060742264977800981521975570331416905055338343929759496796586000541383 : Int) * 430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P06LogY) * q11EdgeS000G030082P06LogP6) / ((1 : Rat) - (q11EdgeS000G030082P06LogY ^ 2))))) + ((q11EdgeS000G030082P06LogK : Rat) * L2.lo)) = N3.frac (27966356189090856255833096645885621455683078601670025146538813338861673959236039936126624332561055893317876060742264977800981521975570331416905055338343929759496796586000541383) (41034790449364100808655269120649442858547378321473461312175040823314942058380508887502221158720078098542167932664190586290886032981562406706737253291393024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13038817100070427687738335598016397028740659324490107929962198668590390510244969844612584561735171094623318873382207972185015791793840843083310218820386585313280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31378896876290881095805041288265130952340574220929399715282798415608609262423258851279736927701682987493886439401891434772855845537556008 : Int) * 13038817100070427687738335598016397028740659324490107929962198668590390510244969844612584561735171094623318873382207972185015791793840843083310218820386585313280 + (223944404518139433050931588533984602611963443349037801137674105940277843035922377715866890024402424909162542232458274869277769317481 : Int) * 2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545) * (430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240 : Int) = (-4999538181449097653287236497765952727322255358079161112207650614450777447958216149792030522940273106674234746490104705292627898754689576648358144220189686019703 : Int) * 2700597838570801005229994854110634463937391681233951534847692101577942241426336489778347495005685712135277502461021744440232567161845237545 * 13038817100070427687738335598016397028740659324490107929962198668590390510244969844612584561735171094623318873382207972185015791793840843083310218820386585313280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P06LogY) * q11EdgeS000G030082P06LogP6) / ((1 : Rat) - (q11EdgeS000G030082P06LogY ^ 2))))) = N3.frac (-4999538181449097653287236497765952727322255358079161112207650614450777447958216149792030522940273106674234746490104705292627898754689576648358144220189686019703) (430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086810071415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4999538181449097653287236497765952727322255358079161112207650614450777447958216149792030522940273106674234746490104705292627898754689576648358144220189686019703 : Int) * 1086810071415 + (1 : Int) * 430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240) * (430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240 : Int) = (-4999538181053185823226526005674671563148483712181037552529620832536500177179173268191073027757273528051158276126781408833375916858474751599807784010470174013047 : Int) * 430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240 * 1086810071415 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P06LogY) * q11EdgeS000G030082P06LogP6) / ((1 : Rat) - (q11EdgeS000G030082P06LogY ^ 2))))) + ((q11EdgeS000G030082P06LogUp - q11EdgeS000G030082P06LogDown) / q11EdgeS000G030082P06LogDown)) = N3.frac (-4999538181053185823226526005674671563148483712181037552529620832536500177179173268191073027757273528051158276126781408833375916858474751599807784010470174013047) (430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G030082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (41034790449364100808655269120649442858547378321473461312175040823314942058380508887502221158720078098542167932664190586290886032981562406706737253291393024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4999538181053185823226526005674671563148483712181037552529620832536500177179173268191073027757273528051158276126781408833375916858474751599807784010470174013047 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240) * (41034790449364100808655269120649442858547378321473461312175040823314942058380508887502221158720078098542167932664190586290886032981562406706737253291393024000000000000000000000 : Int) = (27966356189128613350263160987542681695099805601143038977188137308894560282545393794383053182170375696924497678073559865743522792109786208518126332833847263307294117640561465657 : Int) * 430280964302324113695365074734541101948441757708173561688752556063482886838084004872215290537260646122569522821612863082105521129196747821749237221072757315338240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P06LogY) * q11EdgeS000G030082P06LogP6) / ((1 : Rat) - (q11EdgeS000G030082P06LogY ^ 2))))) + ((q11EdgeS000G030082P06LogUp - q11EdgeS000G030082P06LogDown) / q11EdgeS000G030082P06LogDown)) + ((q11EdgeS000G030082P06LogK : Rat) * L2.hi)) = N3.frac (27966356189128613350263160987542681695099805601143038977188137308894560282545393794383053182170375696924497678073559865743522792109786208518126332833847263307294117640561465657) (41034790449364100808655269120649442858547378321473461312175040823314942058380508887502221158720078098542167932664190586290886032981562406706737253291393024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (41034790449364100808655269120649442858547378321473461312175040823314942058380508887502221158720078098542167932664190586290886032981562406706737253291393024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749347894303 : Int) * 41034790449364100808655269120649442858547378321473461312175040823314942058380508887502221158720078098542167932664190586290886032981562406706737253291393024000000000000000000000 ≤ (27966356189090856255833096645885621455683078601670025146538813338861673959236039936126624332561055893317876060742264977800981521975570331416905055338343929759496796586000541383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34855329081835355507987037968853368743914418322441408671105314175922110387361249823952854416974034551228507894123230342970452113494624281714574030009388736931014829639580254208 rfl
  have hInt115 : (27966356189090856255833096645885621455683078601670025146538813338861673959236039936126624332561055893317876060742264977800981521975570331416905055338343929759496796586000541383 : Int) * 1099511627776 < ((749347894303 : Int)+1) * 41034790449364100808655269120649442858547378321473461312175040823314942058380508887502221158720078098542167932664190586290886032981562406706737253291393024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6179461367528745300668231151796074114632959999032052641069726647392831671019259063549366741746043547313660038540960243320433919486938124992163223282004287068985170360419745791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P06LogY) * q11EdgeS000G030082P06LogP6) / ((1 : Rat) - (q11EdgeS000G030082P06LogY ^ 2))))) + ((q11EdgeS000G030082P06LogK : Rat) * L2.lo))) = N3.frac (749347894303) 1099511627776 := root129_rdn_cert (749347894303 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (41034790449364100808655269120649442858547378321473461312175040823314942058380508887502221158720078098542167932664190586290886032981562406706737253291393024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749347894305 : Int)-1) * 41034790449364100808655269120649442858547378321473461312175040823314942058380508887502221158720078098542167932664190586290886032981562406706737253291393024000000000000000000000 < (27966356189128613350263160987542681695099805601143038977188137308894560282545393794383053182170375696924497678073559865743522792109786208518126332833847263307294117640561465657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35334902989363441987099877852177705878148771122767344683763758946042640227292802587120952181923126496728155269030107240009799105460433011654903566290897284963373587108391288831 rfl
  have hInt119 : (27966356189128613350263160987542681695099805601143038977188137308894560282545393794383053182170375696924497678073559865743522792109786208518126332833847263307294117640561465657 : Int) * 1099511627776 ≤ (749347894305 : Int) * 41034790449364100808655269120649442858547378321473461312175040823314942058380508887502221158720078098542167932664190586290886032981562406706737253291393024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5699887460000658821555391268471736980398607198706116628411281877272301831087706300381268976796951601814012663634083346281086927521129395051833687000495739036626412891608711168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P06LogY) * q11EdgeS000G030082P06LogP6) / ((1 : Rat) - (q11EdgeS000G030082P06LogY ^ 2))))) + ((q11EdgeS000G030082P06LogUp - q11EdgeS000G030082P06LogDown) / q11EdgeS000G030082P06LogDown)) + ((q11EdgeS000G030082P06LogK : Rat) * L2.hi))) = N3.frac (749347894305) 1099511627776 := root129_rup_cert (749347894305 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G030082P06LogPositive.lo = N3.frac (749347894303) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G030082P06LogPositive.hi = N3.frac (749347894305) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749347894303 : Int) * 1099511627776 = (749347894303 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P06LogY) * q11EdgeS000G030082P06LogP6) / ((1 : Rat) - (q11EdgeS000G030082P06LogY ^ 2))))) + ((q11EdgeS000G030082P06LogK : Rat) * L2.lo))) = q11EdgeS000G030082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749347894305 : Int) * 1099511627776 = (749347894305 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G030082P06LogY * q11EdgeS000G030082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P06LogY) * q11EdgeS000G030082P06LogP6) / ((1 : Rat) - (q11EdgeS000G030082P06LogY ^ 2))))) + ((q11EdgeS000G030082P06LogUp - q11EdgeS000G030082P06LogDown) / q11EdgeS000G030082P06LogDown)) + ((q11EdgeS000G030082P06LogK : Rat) * L2.hi))) = q11EdgeS000G030082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G030082P06LogValue : QI := ⟨((749347894303 : Rat) / 1099511627776), ((749347894305 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082P06LogValue_exact : logI q11EdgeS000G030082P06LogArgument = q11EdgeS000G030082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082P06LogArgument q11EdgeS000G030082P06LogK q11EdgeS000G030082P06LogPositive q11EdgeS000G030082P06LogValue q11EdgeS000G030082P06LogK_exact q11EdgeS000G030082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P06LogArgument = N3.frac (126659908300133358244206413542279790401) (64070091735380189716260827910025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt7 : (0 : Int) * 64070091735380189716260827910025000000 < (126659908300133358244206413542279790401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126659908300133358244206413542279790400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P06LogPositive.lo = N3.frac (749347894303) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G030082P06LogPositive.hi = N3.frac (749347894305) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G030082P06LogValue.lo = N3.frac (749347894303) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G030082P06LogValue.hi = N3.frac (749347894305) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749347894303 : Int) * 1099511627776 = (749347894303 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G030082P06LogPositive.lo = q11EdgeS000G030082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749347894305 : Int) * 1099511627776 = (749347894305 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G030082P06LogPositive.hi = q11EdgeS000G030082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082P06AtanMagnitude : Rat := ((11246162659198406049 : Rat) / 428641742000000000)
def q11EdgeS000G030082P06AtanReduced : Rat := ((428641742000000000 : Rat) / 11246162659198406049)
def q11EdgeS000G030082P06AtanRatio : Rat := ((428641742000000000 : Rat) / 11246162659198406049)
def q11EdgeS000G030082P06AtanDown : Rat := ((41907323747 : Rat) / 1099511627776)
def q11EdgeS000G030082P06AtanUp : Rat := ((10476830937 : Rat) / 274877906944)
def q11EdgeS000G030082P06AtanIndex : Nat := 0
theorem q11EdgeS000G030082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082P06AtanArgument = q11EdgeS000G030082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082P06AtanArgument = N3.frac (11246162659198406049) (428641742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (0 : Int) * 428641742000000000 ≤ (11246162659198406049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11246162659198406049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082P06AtanMagnitude = N3.frac (11246162659198406049) (428641742000000000) := rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11246162659198406049 : Int) * 428641742000000000 = (11246162659198406049 : Int) * 428641742000000000 := rfl
  have hBridge11 : q11EdgeS000G030082P06AtanArgument = q11EdgeS000G030082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082P06AtanMagnitude = q11EdgeS000G030082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G030082P06AtanMagnitude = N3.frac (11246162659198406049) (428641742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (1 : Int) * 428641742000000000 < (11246162659198406049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10817520917198406048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11246162659198406049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11246162659198406049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 428641742000000000 * (11246162659198406049 : Int) = (428641742000000000 : Int) * 1 * (11246162659198406049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082P06AtanMagnitude) = N3.frac (428641742000000000) (11246162659198406049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082P06AtanReduced = N3.frac (428641742000000000) (11246162659198406049) := rfl
  have hInt14 : (11246162659198406049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11246162659198406049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (428641742000000000 : Int) * 11246162659198406049 = (428641742000000000 : Int) * 11246162659198406049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082P06AtanMagnitude) = q11EdgeS000G030082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082P06AtanIndex_exact : atIdx q11EdgeS000G030082P06AtanReduced = q11EdgeS000G030082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G030082P06AtanReduced = N3.frac (428641742000000000) (11246162659198406049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11246162659198406049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11246162659198406048 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (428641742000000000 : Int) * 8 < (1 : Int) * 11246162659198406049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7817028723198406048 rfl
  have hBridge13 : q11EdgeS000G030082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082P06AtanIndex]
theorem q11EdgeS000G030082P06AtanRatio_exact : (q11EdgeS000G030082P06AtanReduced - (q11EdgeS000G030082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082P06AtanReduced * ((q11EdgeS000G030082P06AtanIndex : Rat) / 4)) = q11EdgeS000G030082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G030082P06AtanReduced = N3.frac (428641742000000000) (11246162659198406049) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11246162659198406049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11246162659198406049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((428641742000000000 : Int) * 1 - (0 : Int) * 11246162659198406049) * (11246162659198406049 : Int) = (428641742000000000 : Int) * 11246162659198406049 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082P06AtanReduced - ((q11EdgeS000G030082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (428641742000000000) (11246162659198406049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11246162659198406049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428641742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11246162659198406049 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082P06AtanReduced * ((q11EdgeS000G030082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082P06AtanReduced * ((q11EdgeS000G030082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11246162659198406049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11246162659198406049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (428641742000000000 : Int) * 1 * (11246162659198406049 : Int) = (428641742000000000 : Int) * 11246162659198406049 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P06AtanReduced - ((q11EdgeS000G030082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P06AtanReduced * ((q11EdgeS000G030082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (428641742000000000) (11246162659198406049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082P06AtanRatio = N3.frac (428641742000000000) (11246162659198406049) := rfl
  have hInt35 : (11246162659198406049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11246162659198406049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (428641742000000000 : Int) * 11246162659198406049 = (428641742000000000 : Int) * 11246162659198406049 := rfl
  have hBridge38 : ((q11EdgeS000G030082P06AtanReduced - ((q11EdgeS000G030082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P06AtanReduced * ((q11EdgeS000G030082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082P06AtanDown_exact : rdn q11EdgeS000G030082P06AtanRatio = q11EdgeS000G030082P06AtanDown := by
  have hBridge1 : q11EdgeS000G030082P06AtanRatio = N3.frac (428641742000000000) (11246162659198406049) := rfl
  have hInt2 : 0 < (11246162659198406049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41907323747 : Int) * 11246162659198406049 ≤ (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8710195990193854397 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 < ((41907323747 : Int)+1) * 11246162659198406049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2535966669004551651 rfl
  have hBridge5 : (rdn q11EdgeS000G030082P06AtanRatio) = N3.frac (41907323747) 1099511627776 := root129_rdn_cert (41907323747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41907323747 : Int) * 1099511627776 = (41907323747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082P06AtanRatio) = q11EdgeS000G030082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082P06AtanUp_exact : rup q11EdgeS000G030082P06AtanRatio = q11EdgeS000G030082P06AtanUp := by
  have hBridge1 : q11EdgeS000G030082P06AtanRatio = N3.frac (428641742000000000) (11246162659198406049) := rfl
  have hInt2 : 0 < (11246162659198406049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41907323748 : Int)-1) * 11246162659198406049 < (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8710195990193854396 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 ≤ (41907323748 : Int) * 11246162659198406049 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2535966669004551652 rfl
  have hBridge5 : (rup q11EdgeS000G030082P06AtanRatio) = N3.frac (41907323748) 1099511627776 := root129_rup_cert (41907323748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P06AtanUp = N3.frac (10476830937) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41907323748 : Int) * 274877906944 = (10476830937 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082P06AtanRatio) = q11EdgeS000G030082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082P06AtanH0 : Rat := ((8943166881902533764173580369138264621070113181199942182587642499056609159023930593455830951766382021138042149168775016784973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G030082P06AtanH1 : Rat := ((2464916890968405695999659830383256240613394097928721812423731833462476755629226801838537644096244763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G030082P06AtanH2 : Rat := ((1223155921393008981967731757313877147990387889900478738916921886033570215613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G030082P06AtanH3 : Rat := ((144525374298710496166316552371761756873767860219759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G030082P06AtanH4 : Rat := ((13282378001708198090687855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G030082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P06AtanP1 : Rat := ((1756223783635870120009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G030082P06AtanP2 : Rat := ((3084321978208291544722070757614260062160081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G030082P06AtanP3 : Rat := ((5416759614520237525068411416872274984307761701661889505239160729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G030082P06AtanP4 : Rat := ((9513042065258708862479090846364252714338802113651785998845036909667540573995669926561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G030082P06AtanP5 : Rat := ((16707030729735841751845376098619471071674960146520153646691128372593736934313000381122794981111695286659049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G030082P06AtanP6 : Rat := ((29341284721497432227226414182589820659996965944465919272141201226113812984922804406439300091574809424684621036123696144295811441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G030082P06AtanH6_exact : hsum (-q11EdgeS000G030082P06AtanDown ^ 2) 6 0 = q11EdgeS000G030082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge8 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (-1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082P06AtanH5_exact : hsum (-q11EdgeS000G030082P06AtanDown ^ 2) 5 1 = q11EdgeS000G030082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge8 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (-1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1756223783635870120009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH6)) = q11EdgeS000G030082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P06AtanDown ^ 2) 5 0 q11EdgeS000G030082P06AtanH6 q11EdgeS000G030082P06AtanH5 q11EdgeS000G030082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_14867c1afdcfec25 : q11EdgeS000G030082P06AtanH4 = N3.frac (13282378001708198090687855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanH4_exact : hsum (-q11EdgeS000G030082P06AtanDown ^ 2) 4 2 = q11EdgeS000G030082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge8 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (-1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P06AtanH4 = N3.frac (13282378001708198090687855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14867c1afdcfec25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1756223783635870120009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1756223783635870120009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH5) = N3.frac (-1756223783635870120009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1756223783635870120009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282378001708198090687855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH5)) = N3.frac (13282378001708198090687855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282378001708198090687855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282378001708198090687855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH5)) = q11EdgeS000G030082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P06AtanDown ^ 2) 4 1 q11EdgeS000G030082P06AtanH5 q11EdgeS000G030082P06AtanH4 q11EdgeS000G030082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9b5192a2f3fc7a55 : q11EdgeS000G030082P06AtanH3 = N3.frac (144525374298710496166316552371761756873767860219759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanH3_exact : hsum (-q11EdgeS000G030082P06AtanDown ^ 2) 3 3 = q11EdgeS000G030082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge8 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (-1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P06AtanH3 = N3.frac (144525374298710496166316552371761756873767860219759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b5192a2f3fc7a55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P06AtanH4 = N3.frac (13282378001708198090687855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14867c1afdcfec25
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1756223783635870120009 : Int) * (13282378001708198090687855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-23326828149841819406892295307180296024208790695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH4) = N3.frac (-23326828149841819406892295307180296024208790695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-23326828149841819406892295307180296024208790695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144525374298710496166316552371761756873767860219759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH4)) = N3.frac (144525374298710496166316552371761756873767860219759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144525374298710496166316552371761756873767860219759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144525374298710496166316552371761756873767860219759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH4)) = q11EdgeS000G030082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P06AtanDown ^ 2) 3 2 q11EdgeS000G030082P06AtanH4 q11EdgeS000G030082P06AtanH3 q11EdgeS000G030082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2b5d96889d396d22 : q11EdgeS000G030082P06AtanH2 = N3.frac (1223155921393008981967731757313877147990387889900478738916921886033570215613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanH2_exact : hsum (-q11EdgeS000G030082P06AtanDown ^ 2) 2 4 = q11EdgeS000G030082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge8 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (-1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P06AtanH2 = N3.frac (1223155921393008981967731757313877147990387889900478738916921886033570215613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b5d96889d396d22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P06AtanH3 = N3.frac (144525374298710496166316552371761756873767860219759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b5192a2f3fc7a55
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1756223783635870120009 : Int) * (144525374298710496166316552371761756873767860219759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-253818899682271686698682140193076695611690126865039812270242292443057831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH3) = N3.frac (-253818899682271686698682140193076695611690126865039812270242292443057831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-253818899682271686698682140193076695611690126865039812270242292443057831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223155921393008981967731757313877147990387889900478738916921886033570215613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH3)) = N3.frac (1223155921393008981967731757313877147990387889900478738916921886033570215613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223155921393008981967731757313877147990387889900478738916921886033570215613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223155921393008981967731757313877147990387889900478738916921886033570215613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH3)) = q11EdgeS000G030082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P06AtanDown ^ 2) 2 3 q11EdgeS000G030082P06AtanH3 q11EdgeS000G030082P06AtanH2 q11EdgeS000G030082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_79e9c3c19bb29993 : q11EdgeS000G030082P06AtanH1 = N3.frac (2464916890968405695999659830383256240613394097928721812423731833462476755629226801838537644096244763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanH1_exact : hsum (-q11EdgeS000G030082P06AtanDown ^ 2) 1 5 = q11EdgeS000G030082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge8 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (-1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P06AtanH1 = N3.frac (2464916890968405695999659830383256240613394097928721812423731833462476755629226801838537644096244763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79e9c3c19bb29993
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P06AtanH2 = N3.frac (1223155921393008981967731757313877147990387889900478738916921886033570215613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b5d96889d396d22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1756223783635870120009 : Int) * (1223155921393008981967731757313877147990387889900478738916921886033570215613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2148135520245449166590240242576451752729625393212136865101223572187027647413033437983566315500517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH2) = N3.frac (-2148135520245449166590240242576451752729625393212136865101223572187027647413033437983566315500517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2148135520245449166590240242576451752729625393212136865101223572187027647413033437983566315500517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464916890968405695999659830383256240613394097928721812423731833462476755629226801838537644096244763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH2)) = N3.frac (2464916890968405695999659830383256240613394097928721812423731833462476755629226801838537644096244763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464916890968405695999659830383256240613394097928721812423731833462476755629226801838537644096244763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464916890968405695999659830383256240613394097928721812423731833462476755629226801838537644096244763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH2)) = q11EdgeS000G030082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P06AtanDown ^ 2) 1 4 q11EdgeS000G030082P06AtanH2 q11EdgeS000G030082P06AtanH1 q11EdgeS000G030082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3e3c2ca5841950f1 : q11EdgeS000G030082P06AtanH0 = N3.frac (8943166881902533764173580369138264621070113181199942182587642499056609159023930593455830951766382021138042149168775016784973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanH0_exact : hsum (-q11EdgeS000G030082P06AtanDown ^ 2) 0 6 = q11EdgeS000G030082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge8 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (-1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P06AtanH0 = N3.frac (8943166881902533764173580369138264621070113181199942182587642499056609159023930593455830951766382021138042149168775016784973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e3c2ca5841950f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P06AtanH1 = N3.frac (2464916890968405695999659830383256240613394097928721812423731833462476755629226801838537644096244763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79e9c3c19bb29993
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1756223783635870120009 : Int) * (2464916890968405695999659830383256240613394097928721812423731833462476755629226801838537644096244763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4328945668604498984179561852171523482317390953317289370592171356734851264424145935890197349295564787362341716795047762867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH1) = N3.frac (-4328945668604498984179561852171523482317390953317289370592171356734851264424145935890197349295564787362341716795047762867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4328945668604498984179561852171523482317390953317289370592171356734851264424145935890197349295564787362341716795047762867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943166881902533764173580369138264621070113181199942182587642499056609159023930593455830951766382021138042149168775016784973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH1)) = N3.frac (8943166881902533764173580369138264621070113181199942182587642499056609159023930593455830951766382021138042149168775016784973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943166881902533764173580369138264621070113181199942182587642499056609159023930593455830951766382021138042149168775016784973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943166881902533764173580369138264621070113181199942182587642499056609159023930593455830951766382021138042149168775016784973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P06AtanDown ^ 2)) * q11EdgeS000G030082P06AtanH1)) = q11EdgeS000G030082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P06AtanDown ^ 2) 0 5 q11EdgeS000G030082P06AtanH1 q11EdgeS000G030082P06AtanH0 q11EdgeS000G030082P06AtanH1_exact hBridge33
theorem q11EdgeS000G030082P06AtanP0_exact : (q11EdgeS000G030082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G030082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9ddaa704d7fc4af5 : q11EdgeS000G030082P06AtanP1 = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanP1_exact : (q11EdgeS000G030082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G030082P06AtanP1 = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ddaa704d7fc4af5
  have hBridge2 : q11EdgeS000G030082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge10 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1756223783635870120009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P06AtanP0 * (q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1756223783635870120009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1756223783635870120009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P06AtanP0 * (q11EdgeS000G030082P06AtanDown ^ 2)) = q11EdgeS000G030082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P06AtanDown ^ 2) 0 q11EdgeS000G030082P06AtanP0 q11EdgeS000G030082P06AtanP1 q11EdgeS000G030082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d03ea444d0f87dad : q11EdgeS000G030082P06AtanP2 = N3.frac (3084321978208291544722070757614260062160081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanP2_exact : (q11EdgeS000G030082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G030082P06AtanP2 = N3.frac (3084321978208291544722070757614260062160081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d03ea444d0f87dad
  have hBridge2 : q11EdgeS000G030082P06AtanP1 = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ddaa704d7fc4af5
  have hBridge3 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge10 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1756223783635870120009 : Int) * (1756223783635870120009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3084321978208291544722070757614260062160081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P06AtanP1 * (q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (3084321978208291544722070757614260062160081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3084321978208291544722070757614260062160081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3084321978208291544722070757614260062160081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P06AtanP1 * (q11EdgeS000G030082P06AtanDown ^ 2)) = q11EdgeS000G030082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P06AtanDown ^ 2) 1 q11EdgeS000G030082P06AtanP1 q11EdgeS000G030082P06AtanP2 q11EdgeS000G030082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f680b45511e7531 : q11EdgeS000G030082P06AtanP3 = N3.frac (5416759614520237525068411416872274984307761701661889505239160729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanP3_exact : (q11EdgeS000G030082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G030082P06AtanP3 = N3.frac (5416759614520237525068411416872274984307761701661889505239160729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f680b45511e7531
  have hBridge2 : q11EdgeS000G030082P06AtanP2 = N3.frac (3084321978208291544722070757614260062160081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d03ea444d0f87dad
  have hBridge3 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge10 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3084321978208291544722070757614260062160081 : Int) * (1756223783635870120009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5416759614520237525068411416872274984307761701661889505239160729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P06AtanP2 * (q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (5416759614520237525068411416872274984307761701661889505239160729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5416759614520237525068411416872274984307761701661889505239160729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5416759614520237525068411416872274984307761701661889505239160729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P06AtanP2 * (q11EdgeS000G030082P06AtanDown ^ 2)) = q11EdgeS000G030082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P06AtanDown ^ 2) 2 q11EdgeS000G030082P06AtanP2 q11EdgeS000G030082P06AtanP3 q11EdgeS000G030082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b78fbe22c2b59950 : q11EdgeS000G030082P06AtanP4 = N3.frac (9513042065258708862479090846364252714338802113651785998845036909667540573995669926561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanP4_exact : (q11EdgeS000G030082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G030082P06AtanP4 = N3.frac (9513042065258708862479090846364252714338802113651785998845036909667540573995669926561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b78fbe22c2b59950
  have hBridge2 : q11EdgeS000G030082P06AtanP3 = N3.frac (5416759614520237525068411416872274984307761701661889505239160729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f680b45511e7531
  have hBridge3 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge10 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5416759614520237525068411416872274984307761701661889505239160729 : Int) * (1756223783635870120009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9513042065258708862479090846364252714338802113651785998845036909667540573995669926561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P06AtanP3 * (q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (9513042065258708862479090846364252714338802113651785998845036909667540573995669926561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9513042065258708862479090846364252714338802113651785998845036909667540573995669926561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9513042065258708862479090846364252714338802113651785998845036909667540573995669926561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P06AtanP3 * (q11EdgeS000G030082P06AtanDown ^ 2)) = q11EdgeS000G030082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P06AtanDown ^ 2) 3 q11EdgeS000G030082P06AtanP3 q11EdgeS000G030082P06AtanP4 q11EdgeS000G030082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ff154c352b7459de : q11EdgeS000G030082P06AtanP5 = N3.frac (16707030729735841751845376098619471071674960146520153646691128372593736934313000381122794981111695286659049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanP5_exact : (q11EdgeS000G030082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G030082P06AtanP5 = N3.frac (16707030729735841751845376098619471071674960146520153646691128372593736934313000381122794981111695286659049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff154c352b7459de
  have hBridge2 : q11EdgeS000G030082P06AtanP4 = N3.frac (9513042065258708862479090846364252714338802113651785998845036909667540573995669926561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b78fbe22c2b59950
  have hBridge3 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge10 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9513042065258708862479090846364252714338802113651785998845036909667540573995669926561 : Int) * (1756223783635870120009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16707030729735841751845376098619471071674960146520153646691128372593736934313000381122794981111695286659049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P06AtanP4 * (q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (16707030729735841751845376098619471071674960146520153646691128372593736934313000381122794981111695286659049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16707030729735841751845376098619471071674960146520153646691128372593736934313000381122794981111695286659049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16707030729735841751845376098619471071674960146520153646691128372593736934313000381122794981111695286659049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P06AtanP4 * (q11EdgeS000G030082P06AtanDown ^ 2)) = q11EdgeS000G030082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P06AtanDown ^ 2) 4 q11EdgeS000G030082P06AtanP4 q11EdgeS000G030082P06AtanP5 q11EdgeS000G030082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_63f19e879479c6b3 : q11EdgeS000G030082P06AtanP6 = N3.frac (29341284721497432227226414182589820659996965944465919272141201226113812984922804406439300091574809424684621036123696144295811441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanP6_exact : (q11EdgeS000G030082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G030082P06AtanP6 = N3.frac (29341284721497432227226414182589820659996965944465919272141201226113812984922804406439300091574809424684621036123696144295811441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_63f19e879479c6b3
  have hBridge2 : q11EdgeS000G030082P06AtanP5 = N3.frac (16707030729735841751845376098619471071674960146520153646691128372593736934313000381122794981111695286659049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff154c352b7459de
  have hBridge3 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41907323747 : Int) * (41907323747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1756223783635870120009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P06AtanDown ^ 2) = (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanDown) := pow_two q11EdgeS000G030082P06AtanDown
  have hBridge10 : (q11EdgeS000G030082P06AtanDown ^ 2) = N3.frac (1756223783635870120009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16707030729735841751845376098619471071674960146520153646691128372593736934313000381122794981111695286659049 : Int) * (1756223783635870120009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29341284721497432227226414182589820659996965944465919272141201226113812984922804406439300091574809424684621036123696144295811441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P06AtanP5 * (q11EdgeS000G030082P06AtanDown ^ 2)) = N3.frac (29341284721497432227226414182589820659996965944465919272141201226113812984922804406439300091574809424684621036123696144295811441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29341284721497432227226414182589820659996965944465919272141201226113812984922804406439300091574809424684621036123696144295811441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29341284721497432227226414182589820659996965944465919272141201226113812984922804406439300091574809424684621036123696144295811441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P06AtanP5 * (q11EdgeS000G030082P06AtanDown ^ 2)) = q11EdgeS000G030082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P06AtanDown ^ 2) 5 q11EdgeS000G030082P06AtanP5 q11EdgeS000G030082P06AtanP6 q11EdgeS000G030082P06AtanP5_exact hBridge19
def q11EdgeS000G030082P06AtanSeries : QI := ⟨((5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773 : Rat) / (45045 * 2 ^ 520)), ((5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G030082P06AtanShifted : QI := ⟨((5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773 : Rat) / (45045 * 2 ^ 520)), ((5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G030082P06AtanPositive : QI := ⟨((4519929440154587038758984568968304535859551823591208835042894500851457801910441120169824943981985828345461292868244987756753630445265898699481154420036343946002682341204593057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4519929440157269136627775689347610506260650512224661205022388042776202109164177294863821887652128010150964174720126941846895597574505855438010209226288466944400003904180155999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G030082P06AtanValue : QI := ⟨((1685221777883 : Rat) / 1099511627776), ((1685221777885 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e754a50b03cee075 : q11EdgeS000G030082P06AtanSeries.lo = N3.frac (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65ac26f4947b6f2a : q11EdgeS000G030082P06AtanSeries.hi = N3.frac (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanSeries_exact : atser q11EdgeS000G030082P06AtanRatio = q11EdgeS000G030082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082P06AtanRatio q11EdgeS000G030082P06AtanDown q11EdgeS000G030082P06AtanUp q11EdgeS000G030082P06AtanH0 q11EdgeS000G030082P06AtanP6 q11EdgeS000G030082P06AtanSeries
    q11EdgeS000G030082P06AtanDown_exact q11EdgeS000G030082P06AtanUp_exact q11EdgeS000G030082P06AtanH0_exact q11EdgeS000G030082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P06AtanDown = N3.frac (41907323747) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082P06AtanUp = N3.frac (10476830937) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G030082P06AtanH0 = N3.frac (8943166881902533764173580369138264621070113181199942182587642499056609159023930593455830951766382021138042149168775016784973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e3c2ca5841950f1
  have hBridge7 : q11EdgeS000G030082P06AtanP6 = N3.frac (29341284721497432227226414182589820659996965944465919272141201226113812984922804406439300091574809424684621036123696144295811441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_63f19e879479c6b3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41907323747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41907323747 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (41907323747 : Int) * (8943166881902533764173580369138264621070113181199942182587642499056609159023930593455830951766382021138042149168775016784973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (374784189843337997754820782433601022880941510670478050983382120409461462107261265900411347240576912870712129722947521571813222595653831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanH0) = N3.frac (374784189843337997754820782433601022880941510670478050983382120409461462107261265900411347240576912870712129722947521571813222595653831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41907323747 : Int) * (29341284721497432227226414182589820659996965944465919272141201226113812984922804406439300091574809424684621036123696144295811441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1229614717976697622975568607019703985305162063872466901945587917680224911427772394063809920441712285630085227132842316257260197394053589427 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanP6) = N3.frac (1229614717976697622975568607019703985305162063872466901945587917680224911427772394063809920441712285630085227132842316257260197394053589427) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1229614717976697622975568607019703985305162063872466901945587917680224911427772394063809920441712285630085227132842316257260197394053589427 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1229614717976697622975568607019703985305162063872466901945587917680224911427772394063809920441712285630085227132842316257260197394053589427 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanP6) / (13 : Rat)) = N3.frac (1229614717976697622975568607019703985305162063872466901945587917680224911427772394063809920441712285630085227132842316257260197394053589427) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((374784189843337997754820782433601022880941510670478050983382120409461462107261265900411347240576912870712129722947521571813222595653831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1229614717976697622975568607019703985305162063872466901945587917680224911427772394063809920441712285630085227132842316257260197394053589427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanH0) - ((q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanP6) / (13 : Rat))) = N3.frac (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((374784189843337997754820782433601022880941510670478050983382120409461462107261265900411347240576912870712129722947521571813222595653831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1229614717976697622975568607019703985305162063872466901945587917680224911427772394063809920441712285630085227132842316257260197394053589427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5890121690504508187297321479737851626843065598073622849604141577999300520615316929722361536752513009153920367603710845029356597081958212936161358393658126247883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanH0) + ((q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanP6) / (13 : Rat))) = N3.frac (5890121690504508187297321479737851626843065598073622849604141577999300520615316929722361536752513009153920367603710845029356597081958212936161358393658126247883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10476830937 : Int) * 1099511627776 - (41907323747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G030082P06AtanUp - q11EdgeS000G030082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5890121690504508187297321479737851626843065598073622849604141577999300520615316929722361536752513009153920367603710845029356597081958212936161358393658126247883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanH0) + ((q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P06AtanUp - q11EdgeS000G030082P06AtanDown)) = N3.frac (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082P06AtanSeries.lo = N3.frac (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e754a50b03cee075
  have hBridge52 : q11EdgeS000G030082P06AtanSeries.hi = N3.frac (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65ac26f4947b6f2a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanH0) - ((q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanP6) / (13 : Rat))) = q11EdgeS000G030082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanH0) + ((q11EdgeS000G030082P06AtanDown * q11EdgeS000G030082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P06AtanUp - q11EdgeS000G030082P06AtanDown)) = q11EdgeS000G030082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_05dfd0dd02dacb53 : q11EdgeS000G030082P06AtanShifted.lo = N3.frac (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34ee6087014d377f : q11EdgeS000G030082P06AtanShifted.hi = N3.frac (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanShifted_exact : atanS q11EdgeS000G030082P06AtanReduced = q11EdgeS000G030082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082P06AtanReduced q11EdgeS000G030082P06AtanRatio q11EdgeS000G030082P06AtanIndex q11EdgeS000G030082P06AtanSeries q11EdgeS000G030082P06AtanShifted
    q11EdgeS000G030082P06AtanIndex_exact q11EdgeS000G030082P06AtanRatio_exact q11EdgeS000G030082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P06AtanSeries.lo = N3.frac (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e754a50b03cee075
  have hBridge5 : q11EdgeS000G030082P06AtanSeries.hi = N3.frac (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65ac26f4947b6f2a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082P06AtanSeries.lo) = N3.frac (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082P06AtanSeries.hi) = N3.frac (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082P06AtanShifted.lo = N3.frac (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05dfd0dd02dacb53
  have hBridge17 : q11EdgeS000G030082P06AtanShifted.hi = N3.frac (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34ee6087014d377f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082P06AtanSeries.lo) = q11EdgeS000G030082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082P06AtanSeries.hi) = q11EdgeS000G030082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_669c201da154d162 : q11EdgeS000G030082P06AtanPositive.lo = N3.frac (4519929440154587038758984568968304535859551823591208835042894500851457801910441120169824943981985828345461292868244987756753630445265898699481154420036343946002682341204593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_747ef4818667352d : q11EdgeS000G030082P06AtanPositive.hi = N3.frac (4519929440157269136627775689347610506260650512224661205022388042776202109164177294863821887652128010150964174720126941846895597574505855438010209226288466944400003904180155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P06AtanPositive_exact : atanP q11EdgeS000G030082P06AtanMagnitude = q11EdgeS000G030082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082P06AtanMagnitude q11EdgeS000G030082P06AtanReduced q11EdgeS000G030082P06AtanShifted q11EdgeS000G030082P06AtanPositive
    q11EdgeS000G030082P06AtanReduced_exact q11EdgeS000G030082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P06AtanMagnitude = N3.frac (11246162659198406049) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (1 : Int) * 428641742000000000 < (11246162659198406049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10817520917198406048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082P06AtanShifted.lo = N3.frac (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05dfd0dd02dacb53
  have hBridge24 : q11EdgeS000G030082P06AtanShifted.hi = N3.frac (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34ee6087014d377f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5890121690645127350746305349800435674059098774316068452940485203489751245861641799697497879110832197566415363444605249141720358410283667000634899205279967225803 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4519929440154587038758984568968304535859551823591208835042894500851457801910441120169824943981985828345461292868244987756753630445265898699481154420036343946002682341204593057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P06AtanShifted.hi) = N3.frac (4519929440154587038758984568968304535859551823591208835042894500851457801910441120169824943981985828345461292868244987756753630445265898699481154420036343946002682341204593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5890121690504508178776091484159337099622375151427074231439368475363104890132392660198402900558050318291717618942644705612865973051360961273348190452866751518773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4519929440157269136627775689347610506260650512224661205022388042776202109164177294863821887652128010150964174720126941846895597574505855438010209226288466944400003904180155999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P06AtanShifted.lo) = N3.frac (4519929440157269136627775689347610506260650512224661205022388042776202109164177294863821887652128010150964174720126941846895597574505855438010209226288466944400003904180155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082P06AtanPositive.lo = N3.frac (4519929440154587038758984568968304535859551823591208835042894500851457801910441120169824943981985828345461292868244987756753630445265898699481154420036343946002682341204593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_669c201da154d162
  have hBridge46 : q11EdgeS000G030082P06AtanPositive.hi = N3.frac (4519929440157269136627775689347610506260650512224661205022388042776202109164177294863821887652128010150964174720126941846895597574505855438010209226288466944400003904180155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_747ef4818667352d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4519929440154587038758984568968304535859551823591208835042894500851457801910441120169824943981985828345461292868244987756753630445265898699481154420036343946002682341204593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4519929440154587038758984568968304535859551823591208835042894500851457801910441120169824943981985828345461292868244987756753630445265898699481154420036343946002682341204593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P06AtanShifted.hi) = q11EdgeS000G030082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4519929440157269136627775689347610506260650512224661205022388042776202109164177294863821887652128010150964174720126941846895597574505855438010209226288466944400003904180155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4519929440157269136627775689347610506260650512224661205022388042776202109164177294863821887652128010150964174720126941846895597574505855438010209226288466944400003904180155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P06AtanShifted.lo) = q11EdgeS000G030082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082P06AtanValue_exact : atanI q11EdgeS000G030082P06AtanArgument = q11EdgeS000G030082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082P06AtanArgument q11EdgeS000G030082P06AtanMagnitude q11EdgeS000G030082P06AtanPositive q11EdgeS000G030082P06AtanValue
    q11EdgeS000G030082P06AtanMagnitude_exact q11EdgeS000G030082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P06AtanArgument = N3.frac (11246162659198406049) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (0 : Int) * 428641742000000000 ≤ (11246162659198406049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11246162659198406049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P06AtanPositive.lo = N3.frac (4519929440154587038758984568968304535859551823591208835042894500851457801910441120169824943981985828345461292868244987756753630445265898699481154420036343946002682341204593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_669c201da154d162
  have hBridge10 : q11EdgeS000G030082P06AtanPositive.hi = N3.frac (4519929440157269136627775689347610506260650512224661205022388042776202109164177294863821887652128010150964174720126941846895597574505855438010209226288466944400003904180155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_747ef4818667352d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1685221777883 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4519929440154587038758984568968304535859551823591208835042894500851457801910441120169824943981985828345461292868244987756753630445265898699481154420036343946002682341204593057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1259240392581261935423499789509350838693659527151472714659876065856717360931417168423563230199419742236043048587495559416413836003820854278476993822991202240112748749737951232 rfl
  have hInt13 : (4519929440154587038758984568968304535859551823591208835042894500851457801910441120169824943981985828345461292868244987756753630445265898699481154420036343946002682341204593057 : Int) * 1099511627776 < ((1685221777883 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1689757206072372275271382808362633237538313292128724354185621127661089576249554138070774795976987312941190765143023308555789990418367296323266676682277636159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G030082P06AtanPositive.lo) = N3.frac (1685221777883) 1099511627776 := root129_rdn_cert (1685221777883 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1685221777885 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4519929440157269136627775689347610506260650512224661205022388042776202109164177294863821887652128010150964174720126941846895597574505855438010209226288466944400003904180155999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1259240587496692962314091252504661520647891030589215667569692233483856119202524092256235130351616946280545905508672004645520608861533769569721383141327234745878453218101428223 rfl
  have hInt17 : (4519929440157269136627775689347610506260650512224661205022388042776202109164177294863821887652128010150964174720126941846895597574505855438010209226288466944400003904180155999 : Int) * 1099511627776 ≤ (1685221777885 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1689757011156941248380791345367322555584081788690981401275804960033950817978447214238102895824790108896687908221846863326683217560654381032022287363941603654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G030082P06AtanPositive.hi) = N3.frac (1685221777885) 1099511627776 := root129_rup_cert (1685221777885 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082P06AtanValue.lo = N3.frac (1685221777883) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G030082P06AtanValue.hi = N3.frac (1685221777885) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685221777883 : Int) * 1099511627776 = (1685221777883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082P06AtanPositive.lo) = q11EdgeS000G030082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685221777885 : Int) * 1099511627776 = (1685221777885 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082P06AtanPositive.hi) = q11EdgeS000G030082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082P06 : EV := ⟨⟨((-464076323911 : Rat) / 549755813888), ((-928152647819 : Rat) / 1099511627776)⟩, ⟨((749347894303 : Rat) / 2199023255552), ((749347894305 : Rat) / 2199023255552)⟩, ⟨((1685221777883 : Rat) / 1099511627776), ((1685221777885 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G030082P06AtU_exact : edge q11EdgeS000G030082P06U q11EdgeS000G030082Y = q11EdgeS000G030082P06 := by
  refine q11Edge082_exact q11EdgeS000G030082P06U q11EdgeS000G030082Y q11EdgeS000G030082P06LogArgument q11EdgeS000G030082P06AtanArgument q11EdgeS000G030082P06LogValue q11EdgeS000G030082P06AtanValue q11EdgeS000G030082P06
    q11EdgeS000G030082P06LogArgument_exact q11EdgeS000G030082P06AtanArgument_exact q11EdgeS000G030082P06LogValue_exact q11EdgeS000G030082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P06U = N3.frac (11246162659198406049) (8004379534691005000) := rfl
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
  have hInt18 : (0 : Int) * 8004379534691005000 ≤ (11246162659198406049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11246162659198406049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082P06LogValue.lo = N3.frac (749347894303) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G030082P06LogValue.hi = N3.frac (749347894305) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749347894303 : Int) * (2199023255552 : Int) = (749347894303 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.lo) = N3.frac (749347894303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749347894305 : Int) * (2199023255552 : Int) = (749347894305 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.hi) = N3.frac (749347894305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082P06AtanValue.lo = N3.frac (1685221777883) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G030082P06AtanValue.hi = N3.frac (1685221777885) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749347894303 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449675361249 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449675361249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11246162659198406049 : Int) * (-1449675361249 : Int) * (17601816743050016737470709760000 : Int) = (-16303284915638463761849061795201 : Int) * 8004379534691005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.lo) - (1 : Rat))) = N3.frac (-16303284915638463761849061795201) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (1685221777883 : Int) * (13751419330507825576148992 : Int) = (1128681872700165925290625 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082P06AtanValue.lo) = N3.frac (1128681872700165925290625) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-16303284915638463761849061795201 : Int) * 13751419330507825576148992 + (1128681872700165925290625 : Int) * 17601816743050016737470709760000) * (17601816743050016737470709760000 : Int) = (-14858572118582251377477061795201 : Int) * 17601816743050016737470709760000 * 13751419330507825576148992 := rfl
  have hBridge57 : ((q11EdgeS000G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P06AtanValue.lo)) = N3.frac (-14858572118582251377477061795201) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749347894305 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449675361247 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449675361247) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11246162659198406049 : Int) * (-1449675361247 : Int) * (17601816743050016737470709760000 : Int) = (-16303284915615971436530664983103 : Int) * 8004379534691005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.hi) - (1 : Rat))) = N3.frac (-16303284915615971436530664983103) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (1685221777885 : Int) * (13751419330507825576148992 : Int) = (1128681872701505430734375 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082P06AtanValue.hi) = N3.frac (1128681872701505430734375) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-16303284915615971436530664983103 : Int) * 13751419330507825576148992 + (1128681872701505430734375 : Int) * 17601816743050016737470709760000) * (17601816743050016737470709760000 : Int) = (-14858572118558044485190664983103 : Int) * 17601816743050016737470709760000 * 13751419330507825576148992 := rfl
  have hBridge77 : ((q11EdgeS000G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P06AtanValue.hi)) = N3.frac (-14858572118558044485190664983103) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17601816743050016737470709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-928152647822 : Int) * 17601816743050016737470709760000 ≤ (-14858572118582251377477061795201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10025141672234668370465887617024 rfl
  have hInt80 : (-14858572118582251377477061795201 : Int) * 1099511627776 < ((-928152647822 : Int)+1) * 17601816743050016737470709760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7576675070815348367004822142975 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P06AtanValue.lo))) = N3.frac (-928152647822) 1099511627776 := root129_rdn_cert (-928152647822 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17601816743050016737470709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-928152647819 : Int)-1) * 17601816743050016737470709760000 < (-14858572118558044485190664983103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1437267727349092147253657731071 rfl
  have hInt84 : (-14858572118558044485190664983103 : Int) * 1099511627776 ≤ (-928152647819 : Int) * 17601816743050016737470709760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16164549015700924590217052028928 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P06AtanValue.hi))) = N3.frac (-928152647819) 1099511627776 := root129_rup_cert (-928152647819 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082P06.g.lo = N3.frac (-464076323911) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-928152647822 : Int) * 549755813888 = (-464076323911 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P06AtanValue.lo))) = q11EdgeS000G030082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082P06.g.hi = N3.frac (-928152647819) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-928152647819 : Int) * 1099511627776 = (-928152647819 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P06AtanValue.hi))) = q11EdgeS000G030082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082P06.l.lo = N3.frac (749347894303) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749347894303 : Int) * 2199023255552 = (749347894303 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.lo) = q11EdgeS000G030082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082P06.l.hi = N3.frac (749347894305) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749347894305 : Int) * 2199023255552 = (749347894305 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P06LogValue.hi) = q11EdgeS000G030082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082P06.a.lo = N3.frac (1685221777883) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1685221777883 : Int) * 1099511627776 = (1685221777883 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G030082P06AtanValue.lo = q11EdgeS000G030082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082P06.a.hi = N3.frac (1685221777885) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1685221777885 : Int) * 1099511627776 = (1685221777885 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G030082P06AtanValue.hi = q11EdgeS000G030082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082P06_exact : edge (q11EdgeS000G030082X - pinnedEdge 6) q11EdgeS000G030082Y = q11EdgeS000G030082P06 := by
  rw [q11EdgeS000G030082P06U_exact]
  exact q11EdgeS000G030082P06AtU_exact

end Li2Lean.P0.Q11Data
end
