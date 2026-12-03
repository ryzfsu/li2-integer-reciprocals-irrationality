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
def q11EdgeS000G030082P08U : Rat := ((9245067775525654799 : Rat) / 8004379534691005000)
def q11EdgeS000G030082P08LogArgument : Rat := ((85655011917047673675294317417711730401 : Rat) / 64070091735380189716260827910025000000)
def q11EdgeS000G030082P08AtanArgument : Rat := ((9245067775525654799 : Rat) / 428641742000000000)
theorem q11EdgeS000G030082P08U_exact : q11EdgeS000G030082X - pinnedEdge 8 = q11EdgeS000G030082P08U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 32 - (40 : Int) * 8004379534691005000) * (8004379534691005000 : Int) = (9245067775525654799 : Int) * 8004379534691005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G030082X - pinnedEdge 8) = N3.frac (9245067775525654799) (8004379534691005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082P08U = N3.frac (9245067775525654799) (8004379534691005000) := rfl
  have hInt9 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9245067775525654799 : Int) * 8004379534691005000 = (9245067775525654799 : Int) * 8004379534691005000 := rfl
  have hBridge12 : (q11EdgeS000G030082X - pinnedEdge 8) = q11EdgeS000G030082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082P08LogArgument_exact : q11EdgeS000G030082P08U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082P08LogArgument := by
  have hBridge1 : q11EdgeS000G030082P08U = N3.frac (9245067775525654799) (8004379534691005000) := rfl
  have hInt2 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9245067775525654799 : Int) * (9245067775525654799 : Int) * (64070091735380189716260827910025000000 : Int) = (85471278174062879111294317417711730401 : Int) * 8004379534691005000 * 8004379534691005000 := rfl
  have hBridge6 : (q11EdgeS000G030082P08U * q11EdgeS000G030082P08U) = N3.frac (85471278174062879111294317417711730401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08U ^ 2) = (q11EdgeS000G030082P08U * q11EdgeS000G030082P08U) := pow_two q11EdgeS000G030082P08U
  have hBridge8 : (q11EdgeS000G030082P08U ^ 2) = N3.frac (85471278174062879111294317417711730401) (64070091735380189716260827910025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((85471278174062879111294317417711730401 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 64070091735380189716260827910025000000) * (64070091735380189716260827910025000000 : Int) = (85655011917047673675294317417711730401 : Int) * 64070091735380189716260827910025000000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082P08U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (85655011917047673675294317417711730401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082P08LogArgument = N3.frac (85655011917047673675294317417711730401) (64070091735380189716260827910025000000) := rfl
  have hInt23 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85655011917047673675294317417711730401 : Int) * 64070091735380189716260827910025000000 = (85655011917047673675294317417711730401 : Int) * 64070091735380189716260827910025000000 := rfl
  have hBridge26 : ((q11EdgeS000G030082P08U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082P08AtanArgument_exact : q11EdgeS000G030082P08U / q11EdgeS000G030082Y = q11EdgeS000G030082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G030082P08U = N3.frac (9245067775525654799) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9245067775525654799 : Int) * 1600875906938201 * (428641742000000000 : Int) = (9245067775525654799 : Int) * 8004379534691005000 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082P08U / q11EdgeS000G030082Y) = N3.frac (9245067775525654799) (428641742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082P08AtanArgument = N3.frac (9245067775525654799) (428641742000000000) := rfl
  have hInt10 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9245067775525654799 : Int) * 428641742000000000 = (9245067775525654799 : Int) * 428641742000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082P08U / q11EdgeS000G030082Y) = q11EdgeS000G030082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082P08LogK : Int := 1
def q11EdgeS000G030082P08LogDown : Rat := ((734966027277 : Rat) / 1099511627776)
def q11EdgeS000G030082P08LogUp : Rat := ((367483013639 : Rat) / 549755813888)
def q11EdgeS000G030082P08LogY : Rat := ((-364545600499 : Rat) / 1834477655053)
theorem q11EdgeS000G030082P08LogK_exact : logRed q11EdgeS000G030082P08LogArgument = q11EdgeS000G030082P08LogK := by
  have hBridge1 : q11EdgeS000G030082P08LogArgument = N3.frac (85655011917047673675294317417711730401) (64070091735380189716260827910025000000) := rfl
  have hInt2 : (64070091735380189716260827910025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (25639068397007556758619437927408429601 : Int) * 85655011917047673675294317417711730401 + (-34276752999792641875212634816993073108 : Int) * 64070091735380189716260827910025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082P08LogArgument.num = (85655011917047673675294317417711730401 : Int) ∧ q11EdgeS000G030082P08LogArgument.den = (64070091735380189716260827910025000000 : Nat) := N3.canonical hInt2 (25639068397007556758619437927408429601) (-34276752999792641875212634816993073108) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 85655011917047673675294317417711730401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (85655011917047673675294317417711730401 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 85655011917047673675294317417711730401 = 126 := N3.log2 hInt5 hInt6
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
  have hInt21 : (85655011917047673675294317417711730401 : Int) * 1 * (128140183470760379432521655820050000000 : Int) = (85655011917047673675294317417711730401 : Int) * 64070091735380189716260827910025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082P08LogArgument / pow2z (1 : Int)) = N3.frac (85655011917047673675294317417711730401) (128140183470760379432521655820050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (85655011917047673675294317417711730401 : Int) * 3 ≤ (4 : Int) * 128140183470760379432521655820050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255595698131898496704203671027064808797 rfl
  have hBridge42 : (q11EdgeS000G030082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (128140183470760379432521655820050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128140183470760379432521655820049999999 rfl
  have hInt45 : (2 : Int) * 128140183470760379432521655820050000000 ≤ (85655011917047673675294317417711730401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 684668809622262160839640613035191203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 125 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G030082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 85655011917047673675294317417711730401 : Int) - (Nat.log2 64070091735380189716260827910025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G030082P08LogDown_exact : rdn (q11EdgeS000G030082P08LogArgument / pow2z q11EdgeS000G030082P08LogK) = q11EdgeS000G030082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G030082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P08LogArgument = N3.frac (85655011917047673675294317417711730401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128140183470760379432521655820050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85655011917047673675294317417711730401 : Int) * 1 * (128140183470760379432521655820050000000 : Int) = (85655011917047673675294317417711730401 : Int) * 64070091735380189716260827910025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P08LogArgument / pow2z q11EdgeS000G030082P08LogK) = N3.frac (85655011917047673675294317417711730401) (128140183470760379432521655820050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (128140183470760379432521655820050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734966027277 : Int) * 128140183470760379432521655820050000000 ≤ (85655011917047673675294317417711730401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35108404983338347498979522829325218176 rfl
  have hInt18 : (85655011917047673675294317417711730401 : Int) * 1099511627776 < ((734966027277 : Int)+1) * 128140183470760379432521655820050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93031778487422031933542132990724781823 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082P08LogArgument / pow2z q11EdgeS000G030082P08LogK)) = N3.frac (734966027277) 1099511627776 := root129_rdn_cert (734966027277 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P08LogDown = N3.frac (734966027277) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734966027277 : Int) * 1099511627776 = (734966027277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082P08LogArgument / pow2z q11EdgeS000G030082P08LogK)) = q11EdgeS000G030082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P08LogUp_exact : rup (q11EdgeS000G030082P08LogArgument / pow2z q11EdgeS000G030082P08LogK) = q11EdgeS000G030082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G030082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P08LogArgument = N3.frac (85655011917047673675294317417711730401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128140183470760379432521655820050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85655011917047673675294317417711730401 : Int) * 1 * (128140183470760379432521655820050000000 : Int) = (85655011917047673675294317417711730401 : Int) * 64070091735380189716260827910025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P08LogArgument / pow2z q11EdgeS000G030082P08LogK) = N3.frac (85655011917047673675294317417711730401) (128140183470760379432521655820050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (128140183470760379432521655820050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734966027278 : Int)-1) * 128140183470760379432521655820050000000 < (85655011917047673675294317417711730401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35108404983338347498979522829325218175 rfl
  have hInt18 : (85655011917047673675294317417711730401 : Int) * 1099511627776 ≤ (734966027278 : Int) * 128140183470760379432521655820050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93031778487422031933542132990724781824 rfl
  have hBridge19 : (rup (q11EdgeS000G030082P08LogArgument / pow2z q11EdgeS000G030082P08LogK)) = N3.frac (734966027278) 1099511627776 := root129_rup_cert (734966027278 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P08LogUp = N3.frac (367483013639) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734966027278 : Int) * 549755813888 = (367483013639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082P08LogArgument / pow2z q11EdgeS000G030082P08LogK)) = q11EdgeS000G030082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P08LogY_exact : logCoordinate q11EdgeS000G030082P08LogDown = q11EdgeS000G030082P08LogY := by
  have hBridge1 : q11EdgeS000G030082P08LogDown = N3.frac (734966027277) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734966027277 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364545600499 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082P08LogDown - (1 : Rat)) = N3.frac (-364545600499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734966027277 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834477655053 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082P08LogDown + (1 : Rat)) = N3.frac (1834477655053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364545600499 : Int) * 1099511627776 * (1834477655053 : Int) = (-364545600499 : Int) * 1099511627776 * (1834477655053 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082P08LogDown - (1 : Rat)) / (q11EdgeS000G030082P08LogDown + (1 : Rat))) = N3.frac (-364545600499) (1834477655053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082P08LogDown = ((q11EdgeS000G030082P08LogDown - (1 : Rat)) / (q11EdgeS000G030082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082P08LogDown = N3.frac (-364545600499) (1834477655053) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt23 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364545600499 : Int) * 1834477655053 = (-364545600499 : Int) * 1834477655053 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082P08LogDown = q11EdgeS000G030082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082P08LogH0 : Rat := ((1515808765978296313739425361535402387118993322018775810447984171257723618632772631282918102302495770255464873696168462906520012 : Rat) / 1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785)
def q11EdgeS000G030082P08LogH1 : Rat := ((151755269016672013989908026196509432101568383841743774097573096856308694964008787477454610902371932227 : Rat) / 444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865)
def q11EdgeS000G030082P08LogH2 : Rat := ((27181020782451566156012599622304175396986472261482968070722401558964716082272 : Rat) / 132061977467918082971666490769387504051515875152904780230735041270617229161985)
def q11EdgeS000G030082P08LogH3 : Rat := ((1156753819703485746331401844570912161427647505274975 : Rat) / 7848432713714522259088832856843805320382005019923333)
def q11EdgeS000G030082P08LogH4 : Rat := ((38214432389364878802201908 : Rat) / 333165518421986611986848091)
def q11EdgeS000G030082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P08LogP1 : Rat := ((132893494843176509049001 : Rat) / 3365308266888753656432809)
def q11EdgeS000G030082P08LogP2 : Rat := ((17660680971633381403435345611048065237419098001 : Rat) / 11325299731189786809651995464421075498386731630481)
def q11EdgeS000G030082P08LogP3 : Rat := ((2346989615630746270827100269254885033022278324059562961110831730147001 : Rat) / 38113124810365969111592060828106061775329256898385217959808092718792851129)
def q11EdgeS000G030082P08LogP4 : Rat := ((311899652381813396639472936525907594246728679958572564025042215637676601480664225608442196001 : Rat) / 128262414001287457369634203906760335583994881325310780215475393507317506708311839463090492728291361)
def q11EdgeS000G030082P08LogP5 : Rat := ((41449434845391064404321766587632442189206239085953654349157994738056379781603501697822643222474436965456216555245001 : Rat) / 431642562169640504354695547389439815863228652950500783624977924734020994043939070679128692756356300626981120789204871663049)
def q11EdgeS000G030082P08LogP6 : Rat := ((5508360255878558120060204443172131641225562263531558901754950010140447187606084912848706899574069654195747364865548362067299650305069294001 : Rat) / 1452610282810533988953559997684076058992578628532852894510276542707344059860201978420341989529221436364435938221905975637574473394234570156756574641)
theorem q11EdgeS000G030082P08LogH6_exact : hsum (q11EdgeS000G030082P08LogY ^ 2) 6 0 = q11EdgeS000G030082P08LogH6 := by
  have hBridge1 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt2 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge6 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge8 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082P08LogH5_exact : hsum (q11EdgeS000G030082P08LogY ^ 2) 5 1 = q11EdgeS000G030082P08LogH5 := by
  have hBridge1 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt2 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge6 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge8 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132893494843176509049001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365308266888753656432809 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH6)) = q11EdgeS000G030082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P08LogY ^ 2) 5 0 q11EdgeS000G030082P08LogH6 q11EdgeS000G030082P08LogH5 q11EdgeS000G030082P08LogH6_exact hBridge32
theorem q11EdgeS000G030082P08LogH4_exact : hsum (q11EdgeS000G030082P08LogY ^ 2) 4 2 = q11EdgeS000G030082P08LogH4 := by
  have hBridge1 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt2 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge6 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge8 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P08LogH4 = N3.frac (38214432389364878802201908) (333165518421986611986848091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37018390935776290220760899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132893494843176509049001 : Int) * (1 : Int) * (37018390935776290220760899 : Int) = (132893494843176509049001 : Int) * 3365308266888753656432809 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH5) = N3.frac (132893494843176509049001) (37018390935776290220760899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37018390935776290220760899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333165518421986611986848091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37018390935776290220760899 + (132893494843176509049001 : Int) * 9) * (333165518421986611986848091 : Int) = (38214432389364878802201908 : Int) * 9 * 37018390935776290220760899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH5)) = N3.frac (38214432389364878802201908) (333165518421986611986848091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333165518421986611986848091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333165518421986611986848091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38214432389364878802201908 : Int) * 333165518421986611986848091 = (38214432389364878802201908 : Int) * 333165518421986611986848091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH5)) = q11EdgeS000G030082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P08LogY ^ 2) 4 1 q11EdgeS000G030082P08LogH5 q11EdgeS000G030082P08LogH4 q11EdgeS000G030082P08LogH5_exact hBridge32
theorem q11EdgeS000G030082P08LogH3_exact : hsum (q11EdgeS000G030082P08LogY ^ 2) 3 3 = q11EdgeS000G030082P08LogH3 := by
  have hBridge1 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt2 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge6 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge8 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P08LogH3 = N3.frac (1156753819703485746331401844570912161427647505274975) (7848432713714522259088832856843805320382005019923333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P08LogH4 = N3.frac (38214432389364878802201908) (333165518421986611986848091) := rfl
  have hInt19 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333165518421986611986848091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1121204673387788894155547550977686474340286431417619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132893494843176509049001 : Int) * (38214432389364878802201908 : Int) * (1121204673387788894155547550977686474340286431417619 : Int) = (5078449473670978882264899084746526726765867693908 : Int) * 3365308266888753656432809 * 333165518421986611986848091 := rfl
  have hBridge23 : ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH4) = N3.frac (5078449473670978882264899084746526726765867693908) (1121204673387788894155547550977686474340286431417619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1121204673387788894155547550977686474340286431417619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7848432713714522259088832856843805320382005019923333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1121204673387788894155547550977686474340286431417619 + (5078449473670978882264899084746526726765867693908 : Int) * 7) * (7848432713714522259088832856843805320382005019923333 : Int) = (1156753819703485746331401844570912161427647505274975 : Int) * 7 * 1121204673387788894155547550977686474340286431417619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH4)) = N3.frac (1156753819703485746331401844570912161427647505274975) (7848432713714522259088832856843805320382005019923333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7848432713714522259088832856843805320382005019923333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7848432713714522259088832856843805320382005019923333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1156753819703485746331401844570912161427647505274975 : Int) * 7848432713714522259088832856843805320382005019923333 = (1156753819703485746331401844570912161427647505274975 : Int) * 7848432713714522259088832856843805320382005019923333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH4)) = q11EdgeS000G030082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P08LogY ^ 2) 3 2 q11EdgeS000G030082P08LogH4 q11EdgeS000G030082P08LogH3 q11EdgeS000G030082P08LogH4_exact hBridge32
theorem q11EdgeS000G030082P08LogH2_exact : hsum (q11EdgeS000G030082P08LogY ^ 2) 2 4 = q11EdgeS000G030082P08LogH2 := by
  have hBridge1 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt2 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge6 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge8 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P08LogH2 = N3.frac (27181020782451566156012599622304175396986472261482968070722401558964716082272) (132061977467918082971666490769387504051515875152904780230735041270617229161985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P08LogH3 = N3.frac (1156753819703485746331401844570912161427647505274975) (7848432713714522259088832856843805320382005019923333) := rfl
  have hInt19 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7848432713714522259088832856843805320382005019923333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26412395493583616594333298153877500810303175030580956046147008254123445832397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132893494843176509049001 : Int) * (1156753819703485746331401844570912161427647505274975 : Int) * (26412395493583616594333298153877500810303175030580956046147008254123445832397 : Int) = (153725057773589912335860293685334917336659446180402404915078660968254049975 : Int) * 3365308266888753656432809 * 7848432713714522259088832856843805320382005019923333 := rfl
  have hBridge23 : ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH3) = N3.frac (153725057773589912335860293685334917336659446180402404915078660968254049975) (26412395493583616594333298153877500810303175030580956046147008254123445832397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26412395493583616594333298153877500810303175030580956046147008254123445832397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132061977467918082971666490769387504051515875152904780230735041270617229161985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26412395493583616594333298153877500810303175030580956046147008254123445832397 + (153725057773589912335860293685334917336659446180402404915078660968254049975 : Int) * 5) * (132061977467918082971666490769387504051515875152904780230735041270617229161985 : Int) = (27181020782451566156012599622304175396986472261482968070722401558964716082272 : Int) * 5 * 26412395493583616594333298153877500810303175030580956046147008254123445832397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH3)) = N3.frac (27181020782451566156012599622304175396986472261482968070722401558964716082272) (132061977467918082971666490769387504051515875152904780230735041270617229161985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132061977467918082971666490769387504051515875152904780230735041270617229161985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132061977467918082971666490769387504051515875152904780230735041270617229161985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27181020782451566156012599622304175396986472261482968070722401558964716082272 : Int) * 132061977467918082971666490769387504051515875152904780230735041270617229161985 = (27181020782451566156012599622304175396986472261482968070722401558964716082272 : Int) * 132061977467918082971666490769387504051515875152904780230735041270617229161985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH3)) = q11EdgeS000G030082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P08LogY ^ 2) 2 3 q11EdgeS000G030082P08LogH3 q11EdgeS000G030082P08LogH2 q11EdgeS000G030082P08LogH3_exact hBridge32
theorem q11EdgeS000G030082P08LogH1_exact : hsum (q11EdgeS000G030082P08LogY ^ 2) 1 5 = q11EdgeS000G030082P08LogH1 := by
  have hBridge1 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt2 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge6 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge8 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P08LogH1 = N3.frac (151755269016672013989908026196509432101568383841743774097573096856308694964008787477454610902371932227) (444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P08LogH2 = N3.frac (27181020782451566156012599622304175396986472261482968070722401558964716082272) (132061977467918082971666490769387504051515875152904780230735041270617229161985) := rfl
  have hInt19 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132061977467918082971666490769387504051515875152904780230735041270617229161985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132893494843176509049001 : Int) * (27181020782451566156012599622304175396986472261482968070722401558964716082272 : Int) * (444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 : Int) = (3612180845185000727980520684201244502054295911009822948699017355356974715908612897585091801195410272 : Int) * 3365308266888753656432809 * 132061977467918082971666490769387504051515875152904780230735041270617229161985 := rfl
  have hBridge23 : ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH2) = N3.frac (3612180845185000727980520684201244502054295911009822948699017355356974715908612897585091801195410272) (444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 + (3612180845185000727980520684201244502054295911009822948699017355356974715908612897585091801195410272 : Int) * 3) * (444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 : Int) = (151755269016672013989908026196509432101568383841743774097573096856308694964008787477454610902371932227 : Int) * 3 * 444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH2)) = N3.frac (151755269016672013989908026196509432101568383841743774097573096856308694964008787477454610902371932227) (444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151755269016672013989908026196509432101568383841743774097573096856308694964008787477454610902371932227 : Int) * 444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 = (151755269016672013989908026196509432101568383841743774097573096856308694964008787477454610902371932227 : Int) * 444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH2)) = q11EdgeS000G030082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P08LogY ^ 2) 1 4 q11EdgeS000G030082P08LogH2 q11EdgeS000G030082P08LogH1 q11EdgeS000G030082P08LogH2_exact hBridge32
theorem q11EdgeS000G030082P08LogH0_exact : hsum (q11EdgeS000G030082P08LogY ^ 2) 0 6 = q11EdgeS000G030082P08LogH0 := by
  have hBridge1 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt2 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge6 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge8 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P08LogH0 = N3.frac (1515808765978296313739425361535402387118993322018775810447984171257723618632772631282918102302495770255464873696168462906520012) (1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P08LogH1 = N3.frac (151755269016672013989908026196509432101568383841743774097573096856308694964008787477454610902371932227) (444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865) := rfl
  have hInt19 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132893494843176509049001 : Int) * (151755269016672013989908026196509432101568383841743774097573096856308694964008787477454610902371932227 : Int) * (1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 : Int) = (20167288060491966150405289830993425152906039545290595187435662054340874270523751379737181901721188582975290161573582594055227 : Int) * 3365308266888753656432809 * 444429264514461039785782516536924562798542263792201853446622238502855160744300523739608557303529565865 := rfl
  have hBridge23 : ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH1) = N3.frac (20167288060491966150405289830993425152906039545290595187435662054340874270523751379737181901721188582975290161573582594055227) (1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 + (20167288060491966150405289830993425152906039545290595187435662054340874270523751379737181901721188582975290161573582594055227 : Int) * 1) * (1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 : Int) = (1515808765978296313739425361535402387118993322018775810447984171257723618632772631282918102302495770255464873696168462906520012 : Int) * 1 * 1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH1)) = N3.frac (1515808765978296313739425361535402387118993322018775810447984171257723618632772631282918102302495770255464873696168462906520012) (1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1515808765978296313739425361535402387118993322018775810447984171257723618632772631282918102302495770255464873696168462906520012 : Int) * 1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 = (1515808765978296313739425361535402387118993322018775810447984171257723618632772631282918102302495770255464873696168462906520012 : Int) * 1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P08LogY ^ 2) * q11EdgeS000G030082P08LogH1)) = q11EdgeS000G030082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P08LogY ^ 2) 0 5 q11EdgeS000G030082P08LogH1 q11EdgeS000G030082P08LogH0 q11EdgeS000G030082P08LogH1_exact hBridge32
theorem q11EdgeS000G030082P08LogP0_exact : (q11EdgeS000G030082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P08LogP0 := by
  have hBridge1 : q11EdgeS000G030082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082P08LogP1_exact : (q11EdgeS000G030082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P08LogP1 := by
  have hBridge1 : q11EdgeS000G030082P08LogP1 = N3.frac (132893494843176509049001) (3365308266888753656432809) := rfl
  have hBridge2 : q11EdgeS000G030082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt4 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge8 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge10 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132893494843176509049001 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1 * 3365308266888753656432809 := rfl
  have hBridge15 : (q11EdgeS000G030082P08LogP0 * (q11EdgeS000G030082P08LogY ^ 2)) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132893494843176509049001 : Int) * 3365308266888753656432809 = (132893494843176509049001 : Int) * 3365308266888753656432809 := rfl
  have hBridge19 : (q11EdgeS000G030082P08LogP0 * (q11EdgeS000G030082P08LogY ^ 2)) = q11EdgeS000G030082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P08LogY ^ 2) 0 q11EdgeS000G030082P08LogP0 q11EdgeS000G030082P08LogP1 q11EdgeS000G030082P08LogP0_exact hBridge19
theorem q11EdgeS000G030082P08LogP2_exact : (q11EdgeS000G030082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P08LogP2 := by
  have hBridge1 : q11EdgeS000G030082P08LogP2 = N3.frac (17660680971633381403435345611048065237419098001) (11325299731189786809651995464421075498386731630481) := rfl
  have hBridge2 : q11EdgeS000G030082P08LogP1 = N3.frac (132893494843176509049001) (3365308266888753656432809) := rfl
  have hBridge3 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt4 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge8 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge10 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge9.trans hBridge8
  have hInt11 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11325299731189786809651995464421075498386731630481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132893494843176509049001 : Int) * (132893494843176509049001 : Int) * (11325299731189786809651995464421075498386731630481 : Int) = (17660680971633381403435345611048065237419098001 : Int) * 3365308266888753656432809 * 3365308266888753656432809 := rfl
  have hBridge15 : (q11EdgeS000G030082P08LogP1 * (q11EdgeS000G030082P08LogY ^ 2)) = N3.frac (17660680971633381403435345611048065237419098001) (11325299731189786809651995464421075498386731630481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11325299731189786809651995464421075498386731630481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11325299731189786809651995464421075498386731630481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17660680971633381403435345611048065237419098001 : Int) * 11325299731189786809651995464421075498386731630481 = (17660680971633381403435345611048065237419098001 : Int) * 11325299731189786809651995464421075498386731630481 := rfl
  have hBridge19 : (q11EdgeS000G030082P08LogP1 * (q11EdgeS000G030082P08LogY ^ 2)) = q11EdgeS000G030082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P08LogY ^ 2) 1 q11EdgeS000G030082P08LogP1 q11EdgeS000G030082P08LogP2 q11EdgeS000G030082P08LogP1_exact hBridge19
theorem q11EdgeS000G030082P08LogP3_exact : (q11EdgeS000G030082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P08LogP3 := by
  have hBridge1 : q11EdgeS000G030082P08LogP3 = N3.frac (2346989615630746270827100269254885033022278324059562961110831730147001) (38113124810365969111592060828106061775329256898385217959808092718792851129) := rfl
  have hBridge2 : q11EdgeS000G030082P08LogP2 = N3.frac (17660680971633381403435345611048065237419098001) (11325299731189786809651995464421075498386731630481) := rfl
  have hBridge3 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt4 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge8 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge10 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge9.trans hBridge8
  have hInt11 : (11325299731189786809651995464421075498386731630481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38113124810365969111592060828106061775329256898385217959808092718792851129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17660680971633381403435345611048065237419098001 : Int) * (132893494843176509049001 : Int) * (38113124810365969111592060828106061775329256898385217959808092718792851129 : Int) = (2346989615630746270827100269254885033022278324059562961110831730147001 : Int) * 11325299731189786809651995464421075498386731630481 * 3365308266888753656432809 := rfl
  have hBridge15 : (q11EdgeS000G030082P08LogP2 * (q11EdgeS000G030082P08LogY ^ 2)) = N3.frac (2346989615630746270827100269254885033022278324059562961110831730147001) (38113124810365969111592060828106061775329256898385217959808092718792851129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38113124810365969111592060828106061775329256898385217959808092718792851129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38113124810365969111592060828106061775329256898385217959808092718792851129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2346989615630746270827100269254885033022278324059562961110831730147001 : Int) * 38113124810365969111592060828106061775329256898385217959808092718792851129 = (2346989615630746270827100269254885033022278324059562961110831730147001 : Int) * 38113124810365969111592060828106061775329256898385217959808092718792851129 := rfl
  have hBridge19 : (q11EdgeS000G030082P08LogP2 * (q11EdgeS000G030082P08LogY ^ 2)) = q11EdgeS000G030082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P08LogY ^ 2) 2 q11EdgeS000G030082P08LogP2 q11EdgeS000G030082P08LogP3 q11EdgeS000G030082P08LogP2_exact hBridge19
theorem q11EdgeS000G030082P08LogP4_exact : (q11EdgeS000G030082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P08LogP4 := by
  have hBridge1 : q11EdgeS000G030082P08LogP4 = N3.frac (311899652381813396639472936525907594246728679958572564025042215637676601480664225608442196001) (128262414001287457369634203906760335583994881325310780215475393507317506708311839463090492728291361) := rfl
  have hBridge2 : q11EdgeS000G030082P08LogP3 = N3.frac (2346989615630746270827100269254885033022278324059562961110831730147001) (38113124810365969111592060828106061775329256898385217959808092718792851129) := rfl
  have hBridge3 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt4 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge8 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge10 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge9.trans hBridge8
  have hInt11 : (38113124810365969111592060828106061775329256898385217959808092718792851129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128262414001287457369634203906760335583994881325310780215475393507317506708311839463090492728291361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2346989615630746270827100269254885033022278324059562961110831730147001 : Int) * (132893494843176509049001 : Int) * (128262414001287457369634203906760335583994881325310780215475393507317506708311839463090492728291361 : Int) = (311899652381813396639472936525907594246728679958572564025042215637676601480664225608442196001 : Int) * 38113124810365969111592060828106061775329256898385217959808092718792851129 * 3365308266888753656432809 := rfl
  have hBridge15 : (q11EdgeS000G030082P08LogP3 * (q11EdgeS000G030082P08LogY ^ 2)) = N3.frac (311899652381813396639472936525907594246728679958572564025042215637676601480664225608442196001) (128262414001287457369634203906760335583994881325310780215475393507317506708311839463090492728291361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128262414001287457369634203906760335583994881325310780215475393507317506708311839463090492728291361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128262414001287457369634203906760335583994881325310780215475393507317506708311839463090492728291361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (311899652381813396639472936525907594246728679958572564025042215637676601480664225608442196001 : Int) * 128262414001287457369634203906760335583994881325310780215475393507317506708311839463090492728291361 = (311899652381813396639472936525907594246728679958572564025042215637676601480664225608442196001 : Int) * 128262414001287457369634203906760335583994881325310780215475393507317506708311839463090492728291361 := rfl
  have hBridge19 : (q11EdgeS000G030082P08LogP3 * (q11EdgeS000G030082P08LogY ^ 2)) = q11EdgeS000G030082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P08LogY ^ 2) 3 q11EdgeS000G030082P08LogP3 q11EdgeS000G030082P08LogP4 q11EdgeS000G030082P08LogP3_exact hBridge19
theorem q11EdgeS000G030082P08LogP5_exact : (q11EdgeS000G030082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P08LogP5 := by
  have hBridge1 : q11EdgeS000G030082P08LogP5 = N3.frac (41449434845391064404321766587632442189206239085953654349157994738056379781603501697822643222474436965456216555245001) (431642562169640504354695547389439815863228652950500783624977924734020994043939070679128692756356300626981120789204871663049) := rfl
  have hBridge2 : q11EdgeS000G030082P08LogP4 = N3.frac (311899652381813396639472936525907594246728679958572564025042215637676601480664225608442196001) (128262414001287457369634203906760335583994881325310780215475393507317506708311839463090492728291361) := rfl
  have hBridge3 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt4 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge8 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge10 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge9.trans hBridge8
  have hInt11 : (128262414001287457369634203906760335583994881325310780215475393507317506708311839463090492728291361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431642562169640504354695547389439815863228652950500783624977924734020994043939070679128692756356300626981120789204871663049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311899652381813396639472936525907594246728679958572564025042215637676601480664225608442196001 : Int) * (132893494843176509049001 : Int) * (431642562169640504354695547389439815863228652950500783624977924734020994043939070679128692756356300626981120789204871663049 : Int) = (41449434845391064404321766587632442189206239085953654349157994738056379781603501697822643222474436965456216555245001 : Int) * 128262414001287457369634203906760335583994881325310780215475393507317506708311839463090492728291361 * 3365308266888753656432809 := rfl
  have hBridge15 : (q11EdgeS000G030082P08LogP4 * (q11EdgeS000G030082P08LogY ^ 2)) = N3.frac (41449434845391064404321766587632442189206239085953654349157994738056379781603501697822643222474436965456216555245001) (431642562169640504354695547389439815863228652950500783624977924734020994043939070679128692756356300626981120789204871663049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431642562169640504354695547389439815863228652950500783624977924734020994043939070679128692756356300626981120789204871663049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431642562169640504354695547389439815863228652950500783624977924734020994043939070679128692756356300626981120789204871663049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41449434845391064404321766587632442189206239085953654349157994738056379781603501697822643222474436965456216555245001 : Int) * 431642562169640504354695547389439815863228652950500783624977924734020994043939070679128692756356300626981120789204871663049 = (41449434845391064404321766587632442189206239085953654349157994738056379781603501697822643222474436965456216555245001 : Int) * 431642562169640504354695547389439815863228652950500783624977924734020994043939070679128692756356300626981120789204871663049 := rfl
  have hBridge19 : (q11EdgeS000G030082P08LogP4 * (q11EdgeS000G030082P08LogY ^ 2)) = q11EdgeS000G030082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P08LogY ^ 2) 4 q11EdgeS000G030082P08LogP4 q11EdgeS000G030082P08LogP5 q11EdgeS000G030082P08LogP4_exact hBridge19
theorem q11EdgeS000G030082P08LogP6_exact : (q11EdgeS000G030082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P08LogP6 := by
  have hBridge1 : q11EdgeS000G030082P08LogP6 = N3.frac (5508360255878558120060204443172131641225562263531558901754950010140447187606084912848706899574069654195747364865548362067299650305069294001) (1452610282810533988953559997684076058992578628532852894510276542707344059860201978420341989529221436364435938221905975637574473394234570156756574641) := rfl
  have hBridge2 : q11EdgeS000G030082P08LogP5 = N3.frac (41449434845391064404321766587632442189206239085953654349157994738056379781603501697822643222474436965456216555245001) (431642562169640504354695547389439815863228652950500783624977924734020994043939070679128692756356300626981120789204871663049) := rfl
  have hBridge3 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hInt4 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge8 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge10 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge9.trans hBridge8
  have hInt11 : (431642562169640504354695547389439815863228652950500783624977924734020994043939070679128692756356300626981120789204871663049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1452610282810533988953559997684076058992578628532852894510276542707344059860201978420341989529221436364435938221905975637574473394234570156756574641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41449434845391064404321766587632442189206239085953654349157994738056379781603501697822643222474436965456216555245001 : Int) * (132893494843176509049001 : Int) * (1452610282810533988953559997684076058992578628532852894510276542707344059860201978420341989529221436364435938221905975637574473394234570156756574641 : Int) = (5508360255878558120060204443172131641225562263531558901754950010140447187606084912848706899574069654195747364865548362067299650305069294001 : Int) * 431642562169640504354695547389439815863228652950500783624977924734020994043939070679128692756356300626981120789204871663049 * 3365308266888753656432809 := rfl
  have hBridge15 : (q11EdgeS000G030082P08LogP5 * (q11EdgeS000G030082P08LogY ^ 2)) = N3.frac (5508360255878558120060204443172131641225562263531558901754950010140447187606084912848706899574069654195747364865548362067299650305069294001) (1452610282810533988953559997684076058992578628532852894510276542707344059860201978420341989529221436364435938221905975637574473394234570156756574641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1452610282810533988953559997684076058992578628532852894510276542707344059860201978420341989529221436364435938221905975637574473394234570156756574641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1452610282810533988953559997684076058992578628532852894510276542707344059860201978420341989529221436364435938221905975637574473394234570156756574641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5508360255878558120060204443172131641225562263531558901754950010140447187606084912848706899574069654195747364865548362067299650305069294001 : Int) * 1452610282810533988953559997684076058992578628532852894510276542707344059860201978420341989529221436364435938221905975637574473394234570156756574641 = (5508360255878558120060204443172131641225562263531558901754950010140447187606084912848706899574069654195747364865548362067299650305069294001 : Int) * 1452610282810533988953559997684076058992578628532852894510276542707344059860201978420341989529221436364435938221905975637574473394234570156756574641 := rfl
  have hBridge19 : (q11EdgeS000G030082P08LogP5 * (q11EdgeS000G030082P08LogY ^ 2)) = q11EdgeS000G030082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P08LogY ^ 2) 5 q11EdgeS000G030082P08LogP5 q11EdgeS000G030082P08LogP6 q11EdgeS000G030082P08LogP5_exact hBridge19
def q11EdgeS000G030082P08LogPositive : QI := ⟨((319243278543 : Rat) / 1099511627776), ((79810820499 : Rat) / 274877906944)⟩
theorem q11EdgeS000G030082P08LogPositive_exact : logPos q11EdgeS000G030082P08LogArgument q11EdgeS000G030082P08LogK = q11EdgeS000G030082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082P08LogArgument q11EdgeS000G030082P08LogK q11EdgeS000G030082P08LogDown q11EdgeS000G030082P08LogUp q11EdgeS000G030082P08LogY q11EdgeS000G030082P08LogH0 q11EdgeS000G030082P08LogP6 q11EdgeS000G030082P08LogPositive
    q11EdgeS000G030082P08LogDown_exact q11EdgeS000G030082P08LogUp_exact q11EdgeS000G030082P08LogY_exact q11EdgeS000G030082P08LogH0_exact q11EdgeS000G030082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P08LogDown = N3.frac (734966027277) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082P08LogUp = N3.frac (367483013639) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G030082P08LogY = N3.frac (-364545600499) (1834477655053) := rfl
  have hBridge7 : q11EdgeS000G030082P08LogH0 = N3.frac (1515808765978296313739425361535402387118993322018775810447984171257723618632772631282918102302495770255464873696168462906520012) (1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785) := rfl
  have hBridge8 : q11EdgeS000G030082P08LogP6 = N3.frac (5508360255878558120060204443172131641225562263531558901754950010140447187606084912848706899574069654195747364865548362067299650305069294001) (1452610282810533988953559997684076058992578628532852894510276542707344059860201978420341989529221436364435938221905975637574473394234570156756574641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734966027277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734966027276 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834477655053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834477655052 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364545600499 : Int) * 1 < (0 : Int) * 1834477655053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364545600498 rfl
  have hBridge16 : q11EdgeS000G030082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G030082P08LogY) = N3.frac (364545600499) (1834477655053) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364545600499) (1834477655053))
  have hInt18 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364545600499 : Int) * (1515808765978296313739425361535402387118993322018775810447984171257723618632772631282918102302495770255464873696168462906520012 : Int) * (2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605 : Int) = (-552581416835206190893096922632113439859891483143705506772615787915193712646259364232363692364900835114185985017970921985723144676900685988 : Int) * 1834477655053 * 1495641477917804347589020071704408961966087282473485215260548509203382744362248879903180920400774581672489583534594880312464785 := rfl
  have hBridge22 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogH0) = N3.frac (-552581416835206190893096922632113439859891483143705506772615787915193712646259364232363692364900835114185985017970921985723144676900685988) (2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-552581416835206190893096922632113439859891483143705506772615787915193712646259364232363692364900835114185985017970921985723144676900685988 : Int) * (2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605 : Int) = (-1105162833670412381786193845264226879719782966287411013545231575830387425292518728464727384729801670228371970035941843971446289353801371976 : Int) * 1 * 2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogH0)) = N3.frac (-1105162833670412381786193845264226879719782966287411013545231575830387425292518728464727384729801670228371970035941843971446289353801371976) (2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1452610282810533988953559997684076058992578628532852894510276542707344059860201978420341989529221436364435938221905975637574473394234570156756574641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2664781105316143546342280949867827959419603336000670735693415688876320538974012188371500282105878820002610901474362048543865766548906771870994215671562245310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364545600499 : Int) * (5508360255878558120060204443172131641225562263531558901754950010140447187606084912848706899574069654195747364865548362067299650305069294001 : Int) * (2664781105316143546342280949867827959419603336000670735693415688876320538974012188371500282105878820002610901474362048543865766548906771870994215671562245310973 : Int) = (2008048497244074264695619766768892649572451019668025828277847196392375459334255934820815937440873709418041998017008182046749624071834194325400523306499 : Int) * 1834477655053 * 1452610282810533988953559997684076058992578628532852894510276542707344059860201978420341989529221436364435938221905975637574473394234570156756574641 := rfl
  have hBridge32 : ((-q11EdgeS000G030082P08LogY) * q11EdgeS000G030082P08LogP6) = N3.frac (2008048497244074264695619766768892649572451019668025828277847196392375459334255934820815937440873709418041998017008182046749624071834194325400523306499) (2664781105316143546342280949867827959419603336000670735693415688876320538974012188371500282105878820002610901474362048543865766548906771870994215671562245310973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834477655053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364545600499 : Int) * (-364545600499 : Int) * (3365308266888753656432809 : Int) = (132893494843176509049001 : Int) * 1834477655053 * 1834477655053 := rfl
  have hBridge37 : (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) = N3.frac (132893494843176509049001) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G030082P08LogY ^ 2) = (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogY) := pow_two q11EdgeS000G030082P08LogY
  have hBridge39 : (q11EdgeS000G030082P08LogY ^ 2) = N3.frac (132893494843176509049001) (3365308266888753656432809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365308266888753656432809 - (132893494843176509049001 : Int) * 1) * (3365308266888753656432809 : Int) = (3232414772045577147383808 : Int) * 1 * 3365308266888753656432809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G030082P08LogY ^ 2)) = N3.frac (3232414772045577147383808) (3365308266888753656432809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2664781105316143546342280949867827959419603336000670735693415688876320538974012188371500282105878820002610901474362048543865766548906771870994215671562245310973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365308266888753656432809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2559550901723257772938711659981772704503274744762936953929299178548164178238159595354766939169559524761872584303434050852186584525808440235673114037580910821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3232414772045577147383808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2008048497244074264695619766768892649572451019668025828277847196392375459334255934820815937440873709418041998017008182046749624071834194325400523306499 : Int) * 3365308266888753656432809 * (2559550901723257772938711659981772704503274744762936953929299178548164178238159595354766939169559524761872584303434050852186584525808440235673114037580910821376 : Int) = (2008048497244074264695619766768892649572451019668025828277847196392375459334255934820815937440873709418041998017008182046749624071834194325400523306499 : Int) * 2664781105316143546342280949867827959419603336000670735693415688876320538974012188371500282105878820002610901474362048543865766548906771870994215671562245310973 * (3232414772045577147383808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G030082P08LogY) * q11EdgeS000G030082P08LogP6) / ((1 : Rat) - (q11EdgeS000G030082P08LogY ^ 2))) = N3.frac (2008048497244074264695619766768892649572451019668025828277847196392375459334255934820815937440873709418041998017008182046749624071834194325400523306499) (2559550901723257772938711659981772704503274744762936953929299178548164178238159595354766939169559524761872584303434050852186584525808440235673114037580910821376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2559550901723257772938711659981772704503274744762936953929299178548164178238159595354766939169559524761872584303434050852186584525808440235673114037580910821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1279775450861628886469355829990886352251637372381468476964649589274082089119079797677383469584779762380936292151717025426093292262904220117836557018790455410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2008048497244074264695619766768892649572451019668025828277847196392375459334255934820815937440873709418041998017008182046749624071834194325400523306499 : Int) * (1279775450861628886469355829990886352251637372381468476964649589274082089119079797677383469584779762380936292151717025426093292262904220117836557018790455410688 : Int) = (2008048497244074264695619766768892649572451019668025828277847196392375459334255934820815937440873709418041998017008182046749624071834194325400523306499 : Int) * 1 * 2559550901723257772938711659981772704503274744762936953929299178548164178238159595354766939169559524761872584303434050852186584525808440235673114037580910821376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G030082P08LogY) * q11EdgeS000G030082P08LogP6) / ((1 : Rat) - (q11EdgeS000G030082P08LogY ^ 2)))) = N3.frac (2008048497244074264695619766768892649572451019668025828277847196392375459334255934820815937440873709418041998017008182046749624071834194325400523306499) (1279775450861628886469355829990886352251637372381468476964649589274082089119079797677383469584779762380936292151717025426093292262904220117836557018790455410688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G030082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G030082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G030082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G030082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367483013639 : Int) * 1099511627776 - (734966027277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G030082P08LogUp - q11EdgeS000G030082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734966027277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734966027277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734966027277 : Int) = (1 : Int) * 1099511627776 * (734966027277 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G030082P08LogUp - q11EdgeS000G030082P08LogDown) / q11EdgeS000G030082P08LogDown) = N3.frac (1) (734966027277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1279775450861628886469355829990886352251637372381468476964649589274082089119079797677383469584779762380936292151717025426093292262904220117836557018790455410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1105162833670412381786193845264226879719782966287411013545231575830387425292518728464727384729801670228371970035941843971446289353801371976 : Int) * 1279775450861628886469355829990886352251637372381468476964649589274082089119079797677383469584779762380936292151717025426093292262904220117836557018790455410688 - (2008048497244074264695619766768892649572451019668025828277847196392375459334255934820815937440873709418041998017008182046749624071834194325400523306499 : Int) * 2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605) * (1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640 : Int) = (-595390780497961036245355776161479551293136358683333863572097577096512034660862891261375548112658931067510464967528430990017923212913537088395965618446875993567113 : Int) * 2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605 * 1279775450861628886469355829990886352251637372381468476964649589274082089119079797677383469584779762380936292151717025426093292262904220117836557018790455410688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P08LogY) * q11EdgeS000G030082P08LogP6) / ((1 : Rat) - (q11EdgeS000G030082P08LogY ^ 2))))) = N3.frac (-595390780497961036245355776161479551293136358683333863572097577096512034660862891261375548112658931067510464967528430990017923212913537088395965618446875993567113) (1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G030082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (140966476988332878482065771449992536244453541288432702149788882790714722913030354148614683854143202357290403121493641316140914207807004378900644622488305664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-595390780497961036245355776161479551293136358683333863572097577096512034660862891261375548112658931067510464967528430990017923212913537088395965618446875993567113 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640) * (140966476988332878482065771449992536244453541288432702149788882790714722913030354148614683854143202357290403121493641316140914207807004378900644622488305664000000000000000000000 : Int) = (40929626519333681674459279097509027129494658227342246576052750390085575293479404821182744990910139437956356581414156925002285711976836276430099975174058765620000965216918872263 : Int) * 1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P08LogY) * q11EdgeS000G030082P08LogP6) / ((1 : Rat) - (q11EdgeS000G030082P08LogY ^ 2))))) + ((q11EdgeS000G030082P08LogK : Rat) * L2.lo)) = N3.frac (40929626519333681674459279097509027129494658227342246576052750390085575293479404821182744990910139437956356581414156925002285711976836276430099975174058765620000965216918872263) (140966476988332878482065771449992536244453541288432702149788882790714722913030354148614683854143202357290403121493641316140914207807004378900644622488305664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1279775450861628886469355829990886352251637372381468476964649589274082089119079797677383469584779762380936292151717025426093292262904220117836557018790455410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1105162833670412381786193845264226879719782966287411013545231575830387425292518728464727384729801670228371970035941843971446289353801371976 : Int) * 1279775450861628886469355829990886352251637372381468476964649589274082089119079797677383469584779762380936292151717025426093292262904220117836557018790455410688 + (2008048497244074264695619766768892649572451019668025828277847196392375459334255934820815937440873709418041998017008182046749624071834194325400523306499 : Int) * 2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605) * (1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640 : Int) = (-595390775859369007611544224714597890056994338170972008138957913774685010994475580199244338676574115579092196211851415570729022684921905482458976726771667155554423 : Int) * 2743720871210657000643554075310454069508865662461484383339435959585976565932902081182363152532423203551395722043112175337949594713439808605 * 1279775450861628886469355829990886352251637372381468476964649589274082089119079797677383469584779762380936292151717025426093292262904220117836557018790455410688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P08LogY) * q11EdgeS000G030082P08LogP6) / ((1 : Rat) - (q11EdgeS000G030082P08LogY ^ 2))))) = N3.frac (-595390775859369007611544224714597890056994338170972008138957913774685010994475580199244338676574115579092196211851415570729022684921905482458976726771667155554423) (1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734966027277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-595390775859369007611544224714597890056994338170972008138957913774685010994475580199244338676574115579092196211851415570729022684921905482458976726771667155554423 : Int) * 734966027277 + (1 : Int) * 1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640) * (1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640 : Int) = (-595390775857357838944032348491547220709723354273295090583360354259197846456703523102556688173056490106730004469748410441115459276685376627932567601289346194346103 : Int) * 1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640 * 734966027277 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P08LogY) * q11EdgeS000G030082P08LogP6) / ((1 : Rat) - (q11EdgeS000G030082P08LogY ^ 2))))) + ((q11EdgeS000G030082P08LogUp - q11EdgeS000G030082P08LogDown) / q11EdgeS000G030082P08LogDown)) = N3.frac (-595390775857357838944032348491547220709723354273295090583360354259197846456703523102556688173056490106730004469748410441115459276685376627932567601289346194346103) (1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G030082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (140966476988332878482065771449992536244453541288432702149788882790714722913030354148614683854143202357290403121493641316140914207807004378900644622488305664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-595390775857357838944032348491547220709723354273295090583360354259197846456703523102556688173056490106730004469748410441115459276685376627932567601289346194346103 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640) * (140966476988332878482065771449992536244453541288432702149788882790714722913030354148614683854143202357290403121493641316140914207807004378900644622488305664000000000000000000000 : Int) = (40929626961896089864500017042653443170609952721368263452806353753352976444664777978152809607355201896671589278438544396625939634407198369862577522793037663998097662390676709177 : Int) * 1478140645745181363872105983639473736850641165100596090894170275611564812932537166317377907370420625549981417435233164367137752563654374236101223356702975999344640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P08LogY) * q11EdgeS000G030082P08LogP6) / ((1 : Rat) - (q11EdgeS000G030082P08LogY ^ 2))))) + ((q11EdgeS000G030082P08LogUp - q11EdgeS000G030082P08LogDown) / q11EdgeS000G030082P08LogDown)) + ((q11EdgeS000G030082P08LogK : Rat) * L2.hi)) = N3.frac (40929626961896089864500017042653443170609952721368263452806353753352976444664777978152809607355201896671589278438544396625939634407198369862577522793037663998097662390676709177) (140966476988332878482065771449992536244453541288432702149788882790714722913030354148614683854143202357290403121493641316140914207807004378900644622488305664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (140966476988332878482065771449992536244453541288432702149788882790714722913030354148614683854143202357290403121493641316140914207807004378900644622488305664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319243278543 : Int) * 140966476988332878482065771449992536244453541288432702149788882790714722913030354148614683854143202357290403121493641316140914207807004378900644622488305664000000000000000000000 ≤ (40929626519333681674459279097509027129494658227342246576052750390085575293479404821182744990910139437956356581414156925002285711976836276430099975174058765620000965216918872263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124560586332649180073498402445711387475991966773314944843890401895335599990169015291394602412053013221219143727858919414680668984506722646757295463051959576345626177225346777088 rfl
  have hInt115 : (40929626519333681674459279097509027129494658227342246576052750390085575293479404821182744990910139437956356581414156925002285711976836276430099975174058765620000965216918872263 : Int) * 1099511627776 < ((319243278543 : Int)+1) * 140966476988332878482065771449992536244453541288432702149788882790714722913030354148614683854143202357290403121493641316140914207807004378900644622488305664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16405890655683698408567369004281148768461574515117757305898480895379122922861338857220081442090189136071259393634721901460245223300281732143349159436346087654373822774653222911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P08LogY) * q11EdgeS000G030082P08LogP6) / ((1 : Rat) - (q11EdgeS000G030082P08LogY ^ 2))))) + ((q11EdgeS000G030082P08LogK : Rat) * L2.lo))) = N3.frac (319243278543) 1099511627776 := root129_rdn_cert (319243278543 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (140966476988332878482065771449992536244453541288432702149788882790714722913030354148614683854143202357290403121493641316140914207807004378900644622488305664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319243281996 : Int)-1) * 140966476988332878482065771449992536244453541288432702149788882790714722913030354148614683854143202357290403121493641316140914207807004378900644622488305664000000000000000000000 < (40929626961896089864500017042653443170609952721368263452806353753352976444664777978152809607355201896671589278438544396625939634407198369862577522793037663998097662390676709177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110795844105798389800441633835119463238523562956629132192275494045118015951518200804917660369692776206650468826073830012539486989757994208848100220117193262593444153374227300351 rfl
  have hInt119 : (40929626961896089864500017042653443170609952721368263452806353753352976444664777978152809607355201896671589278438544396625939634407198369862577522793037663998097662390676709177 : Int) * 1099511627776 ≤ (319243281996 : Int) * 140966476988332878482065771449992536244453541288432702149788882790714722913030354148614683854143202357290403121493641316140914207807004378900644622488305664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30170632882534488681624137614873073005929978331803569957513388745596706961512153343697023484450426150639934295419811303601427218049010170052544402371112401406555846625772699648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P08LogY) * q11EdgeS000G030082P08LogP6) / ((1 : Rat) - (q11EdgeS000G030082P08LogY ^ 2))))) + ((q11EdgeS000G030082P08LogUp - q11EdgeS000G030082P08LogDown) / q11EdgeS000G030082P08LogDown)) + ((q11EdgeS000G030082P08LogK : Rat) * L2.hi))) = N3.frac (319243281996) 1099511627776 := root129_rup_cert (319243281996 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G030082P08LogPositive.lo = N3.frac (319243278543) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G030082P08LogPositive.hi = N3.frac (79810820499) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319243278543 : Int) * 1099511627776 = (319243278543 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P08LogY) * q11EdgeS000G030082P08LogP6) / ((1 : Rat) - (q11EdgeS000G030082P08LogY ^ 2))))) + ((q11EdgeS000G030082P08LogK : Rat) * L2.lo))) = q11EdgeS000G030082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319243281996 : Int) * 274877906944 = (79810820499 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G030082P08LogY * q11EdgeS000G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P08LogY) * q11EdgeS000G030082P08LogP6) / ((1 : Rat) - (q11EdgeS000G030082P08LogY ^ 2))))) + ((q11EdgeS000G030082P08LogUp - q11EdgeS000G030082P08LogDown) / q11EdgeS000G030082P08LogDown)) + ((q11EdgeS000G030082P08LogK : Rat) * L2.hi))) = q11EdgeS000G030082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G030082P08LogValue : QI := ⟨((319243278543 : Rat) / 1099511627776), ((79810820499 : Rat) / 274877906944)⟩
theorem q11EdgeS000G030082P08LogValue_exact : logI q11EdgeS000G030082P08LogArgument = q11EdgeS000G030082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082P08LogArgument q11EdgeS000G030082P08LogK q11EdgeS000G030082P08LogPositive q11EdgeS000G030082P08LogValue q11EdgeS000G030082P08LogK_exact q11EdgeS000G030082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P08LogArgument = N3.frac (85655011917047673675294317417711730401) (64070091735380189716260827910025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt7 : (0 : Int) * 64070091735380189716260827910025000000 < (85655011917047673675294317417711730401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85655011917047673675294317417711730400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P08LogPositive.lo = N3.frac (319243278543) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G030082P08LogPositive.hi = N3.frac (79810820499) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G030082P08LogValue.lo = N3.frac (319243278543) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G030082P08LogValue.hi = N3.frac (79810820499) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319243278543 : Int) * 1099511627776 = (319243278543 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G030082P08LogPositive.lo = q11EdgeS000G030082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79810820499 : Int) * 274877906944 = (79810820499 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G030082P08LogPositive.hi = q11EdgeS000G030082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082P08AtanMagnitude : Rat := ((9245067775525654799 : Rat) / 428641742000000000)
def q11EdgeS000G030082P08AtanReduced : Rat := ((428641742000000000 : Rat) / 9245067775525654799)
def q11EdgeS000G030082P08AtanRatio : Rat := ((428641742000000000 : Rat) / 9245067775525654799)
def q11EdgeS000G030082P08AtanDown : Rat := ((1593067619 : Rat) / 34359738368)
def q11EdgeS000G030082P08AtanUp : Rat := ((50978163809 : Rat) / 1099511627776)
def q11EdgeS000G030082P08AtanIndex : Nat := 0
theorem q11EdgeS000G030082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082P08AtanArgument = q11EdgeS000G030082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082P08AtanArgument = N3.frac (9245067775525654799) (428641742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (0 : Int) * 428641742000000000 ≤ (9245067775525654799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9245067775525654799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082P08AtanMagnitude = N3.frac (9245067775525654799) (428641742000000000) := rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9245067775525654799 : Int) * 428641742000000000 = (9245067775525654799 : Int) * 428641742000000000 := rfl
  have hBridge11 : q11EdgeS000G030082P08AtanArgument = q11EdgeS000G030082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082P08AtanMagnitude = q11EdgeS000G030082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G030082P08AtanMagnitude = N3.frac (9245067775525654799) (428641742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (1 : Int) * 428641742000000000 < (9245067775525654799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8816426033525654798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9245067775525654799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9245067775525654799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 428641742000000000 * (9245067775525654799 : Int) = (428641742000000000 : Int) * 1 * (9245067775525654799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082P08AtanMagnitude) = N3.frac (428641742000000000) (9245067775525654799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082P08AtanReduced = N3.frac (428641742000000000) (9245067775525654799) := rfl
  have hInt14 : (9245067775525654799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9245067775525654799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (428641742000000000 : Int) * 9245067775525654799 = (428641742000000000 : Int) * 9245067775525654799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082P08AtanMagnitude) = q11EdgeS000G030082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082P08AtanIndex_exact : atIdx q11EdgeS000G030082P08AtanReduced = q11EdgeS000G030082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G030082P08AtanReduced = N3.frac (428641742000000000) (9245067775525654799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9245067775525654799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9245067775525654798 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (428641742000000000 : Int) * 8 < (1 : Int) * 9245067775525654799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5815933839525654798 rfl
  have hBridge13 : q11EdgeS000G030082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082P08AtanIndex]
theorem q11EdgeS000G030082P08AtanRatio_exact : (q11EdgeS000G030082P08AtanReduced - (q11EdgeS000G030082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082P08AtanReduced * ((q11EdgeS000G030082P08AtanIndex : Rat) / 4)) = q11EdgeS000G030082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G030082P08AtanReduced = N3.frac (428641742000000000) (9245067775525654799) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9245067775525654799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9245067775525654799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((428641742000000000 : Int) * 1 - (0 : Int) * 9245067775525654799) * (9245067775525654799 : Int) = (428641742000000000 : Int) * 9245067775525654799 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082P08AtanReduced - ((q11EdgeS000G030082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (428641742000000000) (9245067775525654799) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9245067775525654799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428641742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9245067775525654799 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082P08AtanReduced * ((q11EdgeS000G030082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082P08AtanReduced * ((q11EdgeS000G030082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9245067775525654799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9245067775525654799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (428641742000000000 : Int) * 1 * (9245067775525654799 : Int) = (428641742000000000 : Int) * 9245067775525654799 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P08AtanReduced - ((q11EdgeS000G030082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P08AtanReduced * ((q11EdgeS000G030082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (428641742000000000) (9245067775525654799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082P08AtanRatio = N3.frac (428641742000000000) (9245067775525654799) := rfl
  have hInt35 : (9245067775525654799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9245067775525654799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (428641742000000000 : Int) * 9245067775525654799 = (428641742000000000 : Int) * 9245067775525654799 := rfl
  have hBridge38 : ((q11EdgeS000G030082P08AtanReduced - ((q11EdgeS000G030082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P08AtanReduced * ((q11EdgeS000G030082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082P08AtanDown_exact : rdn q11EdgeS000G030082P08AtanRatio = q11EdgeS000G030082P08AtanDown := by
  have hBridge1 : q11EdgeS000G030082P08AtanRatio = N3.frac (428641742000000000) (9245067775525654799) := rfl
  have hInt2 : 0 < (9245067775525654799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50978163808 : Int) * 9245067775525654799 ≤ (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2351222142116685408 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 < ((50978163808 : Int)+1) * 9245067775525654799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6893845633408969390 rfl
  have hBridge5 : (rdn q11EdgeS000G030082P08AtanRatio) = N3.frac (50978163808) 1099511627776 := root129_rdn_cert (50978163808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50978163808 : Int) * 34359738368 = (1593067619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082P08AtanRatio) = q11EdgeS000G030082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082P08AtanUp_exact : rup q11EdgeS000G030082P08AtanRatio = q11EdgeS000G030082P08AtanUp := by
  have hBridge1 : q11EdgeS000G030082P08AtanRatio = N3.frac (428641742000000000) (9245067775525654799) := rfl
  have hInt2 : 0 < (9245067775525654799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50978163809 : Int)-1) * 9245067775525654799 < (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2351222142116685407 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 ≤ (50978163809 : Int) * 9245067775525654799 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6893845633408969391 rfl
  have hBridge5 : (rup q11EdgeS000G030082P08AtanRatio) = N3.frac (50978163809) 1099511627776 := root129_rup_cert (50978163809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P08AtanUp = N3.frac (50978163809) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50978163809 : Int) * 1099511627776 = (50978163809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082P08AtanRatio) = q11EdgeS000G030082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082P08AtanH0 : Rat := ((721935056524570207643453959454180849316991187063025545872972390005719742079587524921383292909850842860910087 : Rat) / (315 * 2 ^ 350))
def q11EdgeS000G030082P08AtanH1 : Rat := ((203717544726645037415852470506852324763101581268221798028574598986334563925695576364593 : Rat) / (315 * 2 ^ 280))
def q11EdgeS000G030082P08AtanH2 : Rat := ((103507875775437458428058380475914757906610132575236334025867534167 : Rat) / (315 * 2 ^ 210))
def q11EdgeS000G030082P08AtanH3 : Rat := ((12523232791703163867007234349542529048749229 : Rat) / (63 * 2 ^ 140))
def q11EdgeS000G030082P08AtanH4 : Rat := ((1178515186176651579565 : Rat) / (9 * 2 ^ 70))
def q11EdgeS000G030082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P08AtanP1 : Rat := ((2537864438706329161 : Rat) / (1 * 2 ^ 70))
def q11EdgeS000G030082P08AtanP2 : Rat := ((6440755909250191162947453919678963921 : Rat) / (1 * 2 ^ 140))
def q11EdgeS000G030082P08AtanP3 : Rat := ((16345765380473709114732686228611240325963945373669200281 : Rat) / (1 * 2 ^ 210))
def q11EdgeS000G030082P08AtanP4 : Rat := ((41483336682541256703329386997371995953466656608617165021083104804019694241 : Rat) / (1 * 2 ^ 280))
def q11EdgeS000G030082P08AtanP5 : Rat := ((105279084965503241249668656656118259811881001732474686067223999464288718193365601618722061801 : Rat) / (1 * 2 ^ 350))
def q11EdgeS000G030082P08AtanP6 : Rat := ((267184045873492820495800381345453580482930440154369821290760257084150106008221667663915316808408328642090478961 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS000G030082P08AtanH6_exact : hsum (-q11EdgeS000G030082P08AtanDown ^ 2) 6 0 = q11EdgeS000G030082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge8 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (-2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082P08AtanH5_exact : hsum (-q11EdgeS000G030082P08AtanDown ^ 2) 5 1 = q11EdgeS000G030082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge8 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (-2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2537864438706329161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH6)) = q11EdgeS000G030082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P08AtanDown ^ 2) 5 0 q11EdgeS000G030082P08AtanH6 q11EdgeS000G030082P08AtanH5 q11EdgeS000G030082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_32fe5e670378286c : q11EdgeS000G030082P08AtanH4 = N3.frac (1178515186176651579565) (((9 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanH4_exact : hsum (-q11EdgeS000G030082P08AtanDown ^ 2) 4 2 = q11EdgeS000G030082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge8 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (-2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P08AtanH4 = N3.frac (1178515186176651579565) (((9 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_32fe5e670378286c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2537864438706329161 : Int) * (1 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (-230714948973302651 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH5) = N3.frac (-230714948973302651) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 70 : Nat) : Int) + (-230714948973302651 : Int) * 9) * (((9 * 2 ^ 70 : Nat) : Int) : Int) = (1178515186176651579565 : Int) * 9 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH5)) = N3.frac (1178515186176651579565) (((9 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1178515186176651579565 : Int) * ((9 * 2 ^ 70 : Nat) : Int) = (1178515186176651579565 : Int) * ((9 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH5)) = q11EdgeS000G030082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P08AtanDown ^ 2) 4 1 q11EdgeS000G030082P08AtanH5 q11EdgeS000G030082P08AtanH4 q11EdgeS000G030082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_23172b856749e848 : q11EdgeS000G030082P08AtanH3 = N3.frac (12523232791703163867007234349542529048749229) (((63 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanH3_exact : hsum (-q11EdgeS000G030082P08AtanDown ^ 2) 3 3 = q11EdgeS000G030082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge8 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (-2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P08AtanH3 = N3.frac (12523232791703163867007234349542529048749229) (((63 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_23172b856749e848
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P08AtanH4 = N3.frac (1178515186176651579565) (((9 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_32fe5e670378286c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2537864438706329161 : Int) * (1178515186176651579565 : Int) * (((9 * 2 ^ 140 : Nat) : Int) : Int) = (-2990911781473092872372454117453471194965 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((9 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH4) = N3.frac (-2990911781473092872372454117453471194965) (((9 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 140 : Nat) : Int) + (-2990911781473092872372454117453471194965 : Int) * 7) * (((63 * 2 ^ 140 : Nat) : Int) : Int) = (12523232791703163867007234349542529048749229 : Int) * 7 * ((9 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH4)) = N3.frac (12523232791703163867007234349542529048749229) (((63 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (12523232791703163867007234349542529048749229 : Int) * ((63 * 2 ^ 140 : Nat) : Int) = (12523232791703163867007234349542529048749229 : Int) * ((63 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH4)) = q11EdgeS000G030082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P08AtanDown ^ 2) 3 2 q11EdgeS000G030082P08AtanH4 q11EdgeS000G030082P08AtanH3 q11EdgeS000G030082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_415fa81acc507c7a : q11EdgeS000G030082P08AtanH2 = N3.frac (103507875775437458428058380475914757906610132575236334025867534167) (((315 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanH2_exact : hsum (-q11EdgeS000G030082P08AtanDown ^ 2) 2 4 = q11EdgeS000G030082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge8 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (-2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P08AtanH2 = N3.frac (103507875775437458428058380475914757906610132575236334025867534167) (((315 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_415fa81acc507c7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P08AtanH3 = N3.frac (12523232791703163867007234349542529048749229) (((63 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_23172b856749e848
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2537864438706329161 : Int) * (12523232791703163867007234349542529048749229 : Int) * (((63 * 2 ^ 210 : Nat) : Int) : Int) = (-31782267159704445540935605039664781460445391935839473018966869 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((63 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH3) = N3.frac (-31782267159704445540935605039664781460445391935839473018966869) (((63 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 210 : Nat) : Int) + (-31782267159704445540935605039664781460445391935839473018966869 : Int) * 5) * (((315 * 2 ^ 210 : Nat) : Int) : Int) = (103507875775437458428058380475914757906610132575236334025867534167 : Int) * 5 * ((63 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH3)) = N3.frac (103507875775437458428058380475914757906610132575236334025867534167) (((315 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (103507875775437458428058380475914757906610132575236334025867534167 : Int) * ((315 * 2 ^ 210 : Nat) : Int) = (103507875775437458428058380475914757906610132575236334025867534167 : Int) * ((315 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH3)) = q11EdgeS000G030082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P08AtanDown ^ 2) 2 3 q11EdgeS000G030082P08AtanH3 q11EdgeS000G030082P08AtanH2 q11EdgeS000G030082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8144981d7bc2e37e : q11EdgeS000G030082P08AtanH1 = N3.frac (203717544726645037415852470506852324763101581268221798028574598986334563925695576364593) (((315 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanH1_exact : hsum (-q11EdgeS000G030082P08AtanDown ^ 2) 1 5 = q11EdgeS000G030082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge8 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (-2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P08AtanH1 = N3.frac (203717544726645037415852470506852324763101581268221798028574598986334563925695576364593) (((315 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_8144981d7bc2e37e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P08AtanH2 = N3.frac (103507875775437458428058380475914757906610132575236334025867534167) (((315 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_415fa81acc507c7a
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2537864438706329161 : Int) * (103507875775437458428058380475914757906610132575236334025867534167 : Int) * (((315 * 2 ^ 280 : Nat) : Int) : Int) = (-262688957056515030691029709617160434351136832252851702865704036250386020851315943887 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((315 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH2) = N3.frac (-262688957056515030691029709617160434351136832252851702865704036250386020851315943887) (((315 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 280 : Nat) : Int) + (-262688957056515030691029709617160434351136832252851702865704036250386020851315943887 : Int) * 3) * (((315 * 2 ^ 280 : Nat) : Int) : Int) = (203717544726645037415852470506852324763101581268221798028574598986334563925695576364593 : Int) * 3 * ((315 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH2)) = N3.frac (203717544726645037415852470506852324763101581268221798028574598986334563925695576364593) (((315 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (203717544726645037415852470506852324763101581268221798028574598986334563925695576364593 : Int) * ((315 * 2 ^ 280 : Nat) : Int) = (203717544726645037415852470506852324763101581268221798028574598986334563925695576364593 : Int) * ((315 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH2)) = q11EdgeS000G030082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P08AtanDown ^ 2) 1 4 q11EdgeS000G030082P08AtanH2 q11EdgeS000G030082P08AtanH1 q11EdgeS000G030082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b813bf161ec236e3 : q11EdgeS000G030082P08AtanH0 = N3.frac (721935056524570207643453959454180849316991187063025545872972390005719742079587524921383292909850842860910087) (((315 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanH0_exact : hsum (-q11EdgeS000G030082P08AtanDown ^ 2) 0 6 = q11EdgeS000G030082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge8 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (-2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P08AtanH0 = N3.frac (721935056524570207643453959454180849316991187063025545872972390005719742079587524921383292909850842860910087) (((315 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_b813bf161ec236e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P08AtanH1 = N3.frac (203717544726645037415852470506852324763101581268221798028574598986334563925695576364593) (((315 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_8144981d7bc2e37e
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2537864438706329161 : Int) * (203717544726645037415852470506852324763101581268221798028574598986334563925695576364593 : Int) * (((315 * 2 ^ 350 : Nat) : Int) : Int) = (-517007512302318513954622565976537033926784524983008104368094401160963888285189620672551319838748403796473 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((315 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH1) = N3.frac (-517007512302318513954622565976537033926784524983008104368094401160963888285189620672551319838748403796473) (((315 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 350 : Nat) : Int) + (-517007512302318513954622565976537033926784524983008104368094401160963888285189620672551319838748403796473 : Int) * 1) * (((315 * 2 ^ 350 : Nat) : Int) : Int) = (721935056524570207643453959454180849316991187063025545872972390005719742079587524921383292909850842860910087 : Int) * 1 * ((315 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH1)) = N3.frac (721935056524570207643453959454180849316991187063025545872972390005719742079587524921383292909850842860910087) (((315 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (721935056524570207643453959454180849316991187063025545872972390005719742079587524921383292909850842860910087 : Int) * ((315 * 2 ^ 350 : Nat) : Int) = (721935056524570207643453959454180849316991187063025545872972390005719742079587524921383292909850842860910087 : Int) * ((315 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P08AtanDown ^ 2)) * q11EdgeS000G030082P08AtanH1)) = q11EdgeS000G030082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P08AtanDown ^ 2) 0 5 q11EdgeS000G030082P08AtanH1 q11EdgeS000G030082P08AtanH0 q11EdgeS000G030082P08AtanH1_exact hBridge33
theorem q11EdgeS000G030082P08AtanP0_exact : (q11EdgeS000G030082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G030082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_33222c30c3d6e0f8 : q11EdgeS000G030082P08AtanP1 = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanP1_exact : (q11EdgeS000G030082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G030082P08AtanP1 = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_33222c30c3d6e0f8
  have hBridge2 : q11EdgeS000G030082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge10 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2537864438706329161 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P08AtanP0 * (q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2537864438706329161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2537864438706329161 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P08AtanP0 * (q11EdgeS000G030082P08AtanDown ^ 2)) = q11EdgeS000G030082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P08AtanDown ^ 2) 0 q11EdgeS000G030082P08AtanP0 q11EdgeS000G030082P08AtanP1 q11EdgeS000G030082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_30b30ef49374a161 : q11EdgeS000G030082P08AtanP2 = N3.frac (6440755909250191162947453919678963921) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanP2_exact : (q11EdgeS000G030082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G030082P08AtanP2 = N3.frac (6440755909250191162947453919678963921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_30b30ef49374a161
  have hBridge2 : q11EdgeS000G030082P08AtanP1 = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_33222c30c3d6e0f8
  have hBridge3 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge10 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2537864438706329161 : Int) * (2537864438706329161 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (6440755909250191162947453919678963921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P08AtanP1 * (q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (6440755909250191162947453919678963921) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6440755909250191162947453919678963921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (6440755909250191162947453919678963921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P08AtanP1 * (q11EdgeS000G030082P08AtanDown ^ 2)) = q11EdgeS000G030082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P08AtanDown ^ 2) 1 q11EdgeS000G030082P08AtanP1 q11EdgeS000G030082P08AtanP2 q11EdgeS000G030082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_68b02be470e74859 : q11EdgeS000G030082P08AtanP3 = N3.frac (16345765380473709114732686228611240325963945373669200281) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanP3_exact : (q11EdgeS000G030082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G030082P08AtanP3 = N3.frac (16345765380473709114732686228611240325963945373669200281) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_68b02be470e74859
  have hBridge2 : q11EdgeS000G030082P08AtanP2 = N3.frac (6440755909250191162947453919678963921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_30b30ef49374a161
  have hBridge3 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge10 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6440755909250191162947453919678963921 : Int) * (2537864438706329161 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (16345765380473709114732686228611240325963945373669200281 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P08AtanP2 * (q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (16345765380473709114732686228611240325963945373669200281) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16345765380473709114732686228611240325963945373669200281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (16345765380473709114732686228611240325963945373669200281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P08AtanP2 * (q11EdgeS000G030082P08AtanDown ^ 2)) = q11EdgeS000G030082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P08AtanDown ^ 2) 2 q11EdgeS000G030082P08AtanP2 q11EdgeS000G030082P08AtanP3 q11EdgeS000G030082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a3731cd61cabd60e : q11EdgeS000G030082P08AtanP4 = N3.frac (41483336682541256703329386997371995953466656608617165021083104804019694241) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanP4_exact : (q11EdgeS000G030082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G030082P08AtanP4 = N3.frac (41483336682541256703329386997371995953466656608617165021083104804019694241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a3731cd61cabd60e
  have hBridge2 : q11EdgeS000G030082P08AtanP3 = N3.frac (16345765380473709114732686228611240325963945373669200281) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_68b02be470e74859
  have hBridge3 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge10 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16345765380473709114732686228611240325963945373669200281 : Int) * (2537864438706329161 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (41483336682541256703329386997371995953466656608617165021083104804019694241 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P08AtanP3 * (q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (41483336682541256703329386997371995953466656608617165021083104804019694241) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41483336682541256703329386997371995953466656608617165021083104804019694241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (41483336682541256703329386997371995953466656608617165021083104804019694241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P08AtanP3 * (q11EdgeS000G030082P08AtanDown ^ 2)) = q11EdgeS000G030082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P08AtanDown ^ 2) 3 q11EdgeS000G030082P08AtanP3 q11EdgeS000G030082P08AtanP4 q11EdgeS000G030082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6d94bd7a2c4ccd22 : q11EdgeS000G030082P08AtanP5 = N3.frac (105279084965503241249668656656118259811881001732474686067223999464288718193365601618722061801) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanP5_exact : (q11EdgeS000G030082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G030082P08AtanP5 = N3.frac (105279084965503241249668656656118259811881001732474686067223999464288718193365601618722061801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_6d94bd7a2c4ccd22
  have hBridge2 : q11EdgeS000G030082P08AtanP4 = N3.frac (41483336682541256703329386997371995953466656608617165021083104804019694241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a3731cd61cabd60e
  have hBridge3 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge10 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41483336682541256703329386997371995953466656608617165021083104804019694241 : Int) * (2537864438706329161 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (105279084965503241249668656656118259811881001732474686067223999464288718193365601618722061801 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P08AtanP4 * (q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (105279084965503241249668656656118259811881001732474686067223999464288718193365601618722061801) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105279084965503241249668656656118259811881001732474686067223999464288718193365601618722061801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (105279084965503241249668656656118259811881001732474686067223999464288718193365601618722061801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P08AtanP4 * (q11EdgeS000G030082P08AtanDown ^ 2)) = q11EdgeS000G030082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P08AtanDown ^ 2) 4 q11EdgeS000G030082P08AtanP4 q11EdgeS000G030082P08AtanP5 q11EdgeS000G030082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_725465e2082e39a6 : q11EdgeS000G030082P08AtanP6 = N3.frac (267184045873492820495800381345453580482930440154369821290760257084150106008221667663915316808408328642090478961) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanP6_exact : (q11EdgeS000G030082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G030082P08AtanP6 = N3.frac (267184045873492820495800381345453580482930440154369821290760257084150106008221667663915316808408328642090478961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_725465e2082e39a6
  have hBridge2 : q11EdgeS000G030082P08AtanP5 = N3.frac (105279084965503241249668656656118259811881001732474686067223999464288718193365601618722061801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_6d94bd7a2c4ccd22
  have hBridge3 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1593067619 : Int) * (1593067619 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2537864438706329161 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P08AtanDown ^ 2) = (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanDown) := pow_two q11EdgeS000G030082P08AtanDown
  have hBridge10 : (q11EdgeS000G030082P08AtanDown ^ 2) = N3.frac (2537864438706329161) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105279084965503241249668656656118259811881001732474686067223999464288718193365601618722061801 : Int) * (2537864438706329161 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (267184045873492820495800381345453580482930440154369821290760257084150106008221667663915316808408328642090478961 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P08AtanP5 * (q11EdgeS000G030082P08AtanDown ^ 2)) = N3.frac (267184045873492820495800381345453580482930440154369821290760257084150106008221667663915316808408328642090478961) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267184045873492820495800381345453580482930440154369821290760257084150106008221667663915316808408328642090478961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (267184045873492820495800381345453580482930440154369821290760257084150106008221667663915316808408328642090478961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P08AtanP5 * (q11EdgeS000G030082P08AtanDown ^ 2)) = q11EdgeS000G030082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P08AtanDown ^ 2) 5 q11EdgeS000G030082P08AtanP5 q11EdgeS000G030082P08AtanP6 q11EdgeS000G030082P08AtanP5_exact hBridge19
def q11EdgeS000G030082P08AtanSeries : QI := ⟨((1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627 : Rat) / (315 * 2 ^ 455)), ((1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637 : Rat) / (315 * 2 ^ 455))⟩
def q11EdgeS000G030082P08AtanShifted : QI := ⟨((1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627 : Rat) / (315 * 2 ^ 455)), ((1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637 : Rat) / (315 * 2 ^ 455))⟩
def q11EdgeS000G030082P08AtanPositive : QI := ⟨((852130598044049023550223441346630907216514223484207865815737102722643039836409716972074844227139205531801294558369651580767217163862773786305552724832207 : Rat) / (6008148193359375 * 2 ^ 455)), ((852130598044557404391200764240181356890003671297688540267837573014332746174949926535195504821342794997048182099547017096226966878238013606431143539200049 : Rat) / (6008148193359375 * 2 ^ 455))⟩
def q11EdgeS000G030082P08AtanValue : QI := ⟨((419041785953 : Rat) / 274877906944), ((838083571907 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7c653a77a1e458da : q11EdgeS000G030082P08AtanSeries.lo = N3.frac (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627) (((315 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_379da3d80cf31601 : q11EdgeS000G030082P08AtanSeries.hi = N3.frac (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637) (((315 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanSeries_exact : atser q11EdgeS000G030082P08AtanRatio = q11EdgeS000G030082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082P08AtanRatio q11EdgeS000G030082P08AtanDown q11EdgeS000G030082P08AtanUp q11EdgeS000G030082P08AtanH0 q11EdgeS000G030082P08AtanP6 q11EdgeS000G030082P08AtanSeries
    q11EdgeS000G030082P08AtanDown_exact q11EdgeS000G030082P08AtanUp_exact q11EdgeS000G030082P08AtanH0_exact q11EdgeS000G030082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P08AtanDown = N3.frac (1593067619) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G030082P08AtanUp = N3.frac (50978163809) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082P08AtanH0 = N3.frac (721935056524570207643453959454180849316991187063025545872972390005719742079587524921383292909850842860910087) (((315 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_b813bf161ec236e3
  have hBridge7 : q11EdgeS000G030082P08AtanP6 = N3.frac (267184045873492820495800381345453580482930440154369821290760257084150106008221667663915316808408328642090478961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_725465e2082e39a6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1593067619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1593067619 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (1593067619 : Int) * (721935056524570207643453959454180849316991187063025545872972390005719742079587524921383292909850842860910087 : Int) * (((315 * 2 ^ 385 : Nat) : Int) : Int) = (1150091361570227475688892800123794425216816926618477709300031401799151345896022606828611244622275663881573180470172853 : Int) * 34359738368 * ((315 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanH0) = N3.frac (1150091361570227475688892800123794425216816926618477709300031401799151345896022606828611244622275663881573180470172853) (((315 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1593067619 : Int) * (267184045873492820495800381345453580482930440154369821290760257084150106008221667663915316808408328642090478961 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (425642251794471982760839113009293751934966866439343923649126949452874892017115286529562865965601735289624582500969863859 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanP6) = N3.frac (425642251794471982760839113009293751934966866439343923649126949452874892017115286529562865965601735289624582500969863859) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (425642251794471982760839113009293751934966866439343923649126949452874892017115286529562865965601735289624582500969863859 : Int) * 1 * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (32741711676497844827756854846868750148843605110718763357625149957913453232085791271504835843507825791509583269305374143 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanP6) / (13 : Rat)) = N3.frac (32741711676497844827756854846868750148843605110718763357625149957913453232085791271504835843507825791509583269305374143) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : ((1150091361570227475688892800123794425216816926618477709300031401799151345896022606828611244622275663881573180470172853 : Int) * ((1 * 2 ^ 455 : Nat) : Int) - (32741711676497844827756854846868750148843605110718763357625149957913453232085791271504835843507825791509583269305374143 : Int) * ((315 * 2 ^ 385 : Nat) : Int)) * (((315 * 2 ^ 455 : Nat) : Int) : Int) = (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627 : Int) * ((315 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanH0) - ((q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanP6) / (13 : Rat))) = N3.frac (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627) (((315 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt37 : ((1150091361570227475688892800123794425216816926618477709300031401799151345896022606828611244622275663881573180470172853 : Int) * ((1 * 2 ^ 455 : Nat) : Int) + (32741711676497844827756854846868750148843605110718763357625149957913453232085791271504835843507825791509583269305374143 : Int) * ((315 * 2 ^ 385 : Nat) : Int)) * (((315 * 2 ^ 455 : Nat) : Int) : Int) = (1357788224529289152366479501647453637813320490555007542771896602768966754377346943411460431288137240612794954555113189105558477456503603717 : Int) * ((315 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanH0) + ((q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanP6) / (13 : Rat))) = N3.frac (1357788224529289152366479501647453637813320490555007542771896602768966754377346943411460431288137240612794954555113189105558477456503603717) (((315 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50978163809 : Int) * 34359738368 - (1593067619 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS000G030082P08AtanUp - q11EdgeS000G030082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt47 : ((1357788224529289152366479501647453637813320490555007542771896602768966754377346943411460431288137240612794954555113189105558477456503603717 : Int) * 1099511627776 + (1 : Int) * ((315 * 2 ^ 455 : Nat) : Int)) * (((315 * 2 ^ 455 : Nat) : Int) : Int) = (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637 : Int) * ((315 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanH0) + ((q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P08AtanUp - q11EdgeS000G030082P08AtanDown)) = N3.frac (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637) (((315 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082P08AtanSeries.lo = N3.frac (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7c653a77a1e458da
  have hBridge52 : q11EdgeS000G030082P08AtanSeries.hi = N3.frac (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_379da3d80cf31601
  have hInt53 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt54 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt55 : (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627 : Int) * ((315 * 2 ^ 455 : Nat) : Int) = (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627 : Int) * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanH0) - ((q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanP6) / (13 : Rat))) = q11EdgeS000G030082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt58 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt59 : (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637 : Int) * ((315 * 2 ^ 455 : Nat) : Int) = (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637 : Int) * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanH0) + ((q11EdgeS000G030082P08AtanDown * q11EdgeS000G030082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P08AtanUp - q11EdgeS000G030082P08AtanDown)) = q11EdgeS000G030082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fc5e262b38c2aac0 : q11EdgeS000G030082P08AtanShifted.lo = N3.frac (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627) (((315 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d58db39a0e1bd3b : q11EdgeS000G030082P08AtanShifted.hi = N3.frac (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637) (((315 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanShifted_exact : atanS q11EdgeS000G030082P08AtanReduced = q11EdgeS000G030082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082P08AtanReduced q11EdgeS000G030082P08AtanRatio q11EdgeS000G030082P08AtanIndex q11EdgeS000G030082P08AtanSeries q11EdgeS000G030082P08AtanShifted
    q11EdgeS000G030082P08AtanIndex_exact q11EdgeS000G030082P08AtanRatio_exact q11EdgeS000G030082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P08AtanSeries.lo = N3.frac (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7c653a77a1e458da
  have hBridge5 : q11EdgeS000G030082P08AtanSeries.hi = N3.frac (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_379da3d80cf31601
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt8 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt9 : ((0 : Int) * ((315 * 2 ^ 455 : Nat) : Int) + (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627 : Int) * 1) * (((315 * 2 ^ 455 : Nat) : Int) : Int) = (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627 : Int) * 1 * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082P08AtanSeries.lo) = N3.frac (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627) (((315 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt13 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : ((0 : Int) * ((315 * 2 ^ 455 : Nat) : Int) + (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637 : Int) * 1) * (((315 * 2 ^ 455 : Nat) : Int) : Int) = (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637 : Int) * 1 * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082P08AtanSeries.hi) = N3.frac (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637) (((315 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082P08AtanShifted.lo = N3.frac (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_fc5e262b38c2aac0
  have hBridge17 : q11EdgeS000G030082P08AtanShifted.hi = N3.frac (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5d58db39a0e1bd3b
  have hInt18 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt19 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt20 : (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627 : Int) * ((315 * 2 ^ 455 : Nat) : Int) = (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627 : Int) * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082P08AtanSeries.lo) = q11EdgeS000G030082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt24 : (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637 : Int) * ((315 * 2 ^ 455 : Nat) : Int) = (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637 : Int) * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082P08AtanSeries.hi) = q11EdgeS000G030082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_337a9fab4388c52f : q11EdgeS000G030082P08AtanPositive.lo = N3.frac (852130598044049023550223441346630907216514223484207865815737102722643039836409716972074844227139205531801294558369651580767217163862773786305552724832207) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c65ae3faddc3c4a8 : q11EdgeS000G030082P08AtanPositive.hi = N3.frac (852130598044557404391200764240181356890003671297688540267837573014332746174949926535195504821342794997048182099547017096226966878238013606431143539200049) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G030082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P08AtanPositive_exact : atanP q11EdgeS000G030082P08AtanMagnitude = q11EdgeS000G030082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082P08AtanMagnitude q11EdgeS000G030082P08AtanReduced q11EdgeS000G030082P08AtanShifted q11EdgeS000G030082P08AtanPositive
    q11EdgeS000G030082P08AtanReduced_exact q11EdgeS000G030082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P08AtanMagnitude = N3.frac (9245067775525654799) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (1 : Int) * 428641742000000000 < (9245067775525654799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8816426033525654798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082P08AtanShifted.lo = N3.frac (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_fc5e262b38c2aac0
  have hBridge24 : q11EdgeS000G030082P08AtanShifted.hi = N3.frac (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637) (((315 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5d58db39a0e1bd3b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt33 : ((157079632679489661923 : Int) * ((315 * 2 ^ 455 : Nat) : Int) - (1357788224555942929028102325157194863033201818880888819589016421530523793802810984914108504751808869577724274840168066774407419263331205637 : Int) * 100000000000000000000) * (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) = (852130598044049023550223441346630907216514223484207865815737102722643039836409716972074844227139205531801294558369651580767217163862773786305552724832207 : Int) * 100000000000000000000 * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P08AtanShifted.hi) = N3.frac (852130598044049023550223441346630907216514223484207865815737102722643039836409716972074844227139205531801294558369651580767217163862773786305552724832207) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((315 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt42 : (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt43 : ((314159265358979323847 : Int) * ((315 * 2 ^ 455 : Nat) : Int) - (1357788224529289131739201145453811396326501937027694949000425383016145839073502469925984895074088739564748373145182940454521017794117893627 : Int) * 200000000000000000000) * (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) = (852130598044557404391200764240181356890003671297688540267837573014332746174949926535195504821342794997048182099547017096226966878238013606431143539200049 : Int) * 200000000000000000000 * ((315 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P08AtanShifted.lo) = N3.frac (852130598044557404391200764240181356890003671297688540267837573014332746174949926535195504821342794997048182099547017096226966878238013606431143539200049) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082P08AtanPositive.lo = N3.frac (852130598044049023550223441346630907216514223484207865815737102722643039836409716972074844227139205531801294558369651580767217163862773786305552724832207) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_337a9fab4388c52f
  have hBridge46 : q11EdgeS000G030082P08AtanPositive.hi = N3.frac (852130598044557404391200764240181356890003671297688540267837573014332746174949926535195504821342794997048182099547017096226966878238013606431143539200049) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c65ae3faddc3c4a8
  have hInt47 : (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt48 : (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt49 : (852130598044049023550223441346630907216514223484207865815737102722643039836409716972074844227139205531801294558369651580767217163862773786305552724832207 : Int) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) = (852130598044049023550223441346630907216514223484207865815737102722643039836409716972074844227139205531801294558369651580767217163862773786305552724832207 : Int) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P08AtanShifted.hi) = q11EdgeS000G030082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt52 : (((6008148193359375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt53 : (852130598044557404391200764240181356890003671297688540267837573014332746174949926535195504821342794997048182099547017096226966878238013606431143539200049 : Int) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) = (852130598044557404391200764240181356890003671297688540267837573014332746174949926535195504821342794997048182099547017096226966878238013606431143539200049 : Int) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P08AtanShifted.lo) = q11EdgeS000G030082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082P08AtanValue_exact : atanI q11EdgeS000G030082P08AtanArgument = q11EdgeS000G030082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082P08AtanArgument q11EdgeS000G030082P08AtanMagnitude q11EdgeS000G030082P08AtanPositive q11EdgeS000G030082P08AtanValue
    q11EdgeS000G030082P08AtanMagnitude_exact q11EdgeS000G030082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P08AtanArgument = N3.frac (9245067775525654799) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (0 : Int) * 428641742000000000 ≤ (9245067775525654799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9245067775525654799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P08AtanPositive.lo = N3.frac (852130598044049023550223441346630907216514223484207865815737102722643039836409716972074844227139205531801294558369651580767217163862773786305552724832207) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_337a9fab4388c52f
  have hBridge10 : q11EdgeS000G030082P08AtanPositive.hi = N3.frac (852130598044557404391200764240181356890003671297688540267837573014332746174949926535195504821342794997048182099547017096226966878238013606431143539200049) (((6008148193359375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c65ae3faddc3c4a8
  have hInt11 : 0 < ((6008148193359375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt12 : (1676167143812 : Int) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) ≤ (852130598044049023550223441346630907216514223484207865815737102722643039836409716972074844227139205531801294558369651580767217163862773786305552724832207 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 347392615509706421280906531405029176233279672380839879448566143832457729355406706482290996401211761350603907140852107108706423877540253787652135040581632 rfl
  have hInt13 : (852130598044049023550223441346630907216514223484207865815737102722643039836409716972074844227139205531801294558369651580767217163862773786305552724832207 : Int) * 1099511627776 < ((1676167143812 : Int)+1) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211577594825049854410101768118216498379506042014924742105802539619449926298207419122567843869382777593830160988966852972014766339778146212347864959418367 rfl
  have hBridge14 : (rdn q11EdgeS000G030082P08AtanPositive.lo) = N3.frac (1676167143812) 1099511627776 := root129_rdn_cert (1676167143812 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6008148193359375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt16 : ((1676167143814 : Int)-1) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) < (852130598044557404391200764240181356890003671297688540267837573014332746174949926535195504821342794997048182099547017096226966878238013606431143539200049 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 347393051168058242980303524356933980980034361132400290605076002172320814076751929106640199406267924523709224441511848490256235156883654846951540888961023 rfl
  have hInt17 : (852130598044557404391200764240181356890003671297688540267837573014332746174949926535195504821342794997048182099547017096226966878238013606431143539200049 : Int) * 1099511627776 ≤ (1676167143814 : Int) * ((6008148193359375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 211577159166698032710704775166311693632751353263364330949292681279586841576862196498218640864326614420724843688307111590464955060434745153048459111038976 rfl
  have hBridge18 : (rup q11EdgeS000G030082P08AtanPositive.hi) = N3.frac (1676167143814) 1099511627776 := root129_rup_cert (1676167143814 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082P08AtanValue.lo = N3.frac (419041785953) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G030082P08AtanValue.hi = N3.frac (838083571907) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676167143812 : Int) * 274877906944 = (419041785953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082P08AtanPositive.lo) = q11EdgeS000G030082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676167143814 : Int) * 549755813888 = (838083571907 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082P08AtanPositive.hi) = q11EdgeS000G030082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082P08 : EV := ⟨⟨((-995813779983 : Rat) / 1099511627776), ((-248953444497 : Rat) / 274877906944)⟩, ⟨((319243278543 : Rat) / 2199023255552), ((79810820499 : Rat) / 549755813888)⟩, ⟨((419041785953 : Rat) / 274877906944), ((838083571907 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G030082P08AtU_exact : edge q11EdgeS000G030082P08U q11EdgeS000G030082Y = q11EdgeS000G030082P08 := by
  refine q11Edge082_exact q11EdgeS000G030082P08U q11EdgeS000G030082Y q11EdgeS000G030082P08LogArgument q11EdgeS000G030082P08AtanArgument q11EdgeS000G030082P08LogValue q11EdgeS000G030082P08AtanValue q11EdgeS000G030082P08
    q11EdgeS000G030082P08LogArgument_exact q11EdgeS000G030082P08AtanArgument_exact q11EdgeS000G030082P08LogValue_exact q11EdgeS000G030082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P08U = N3.frac (9245067775525654799) (8004379534691005000) := rfl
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
  have hInt18 : (0 : Int) * 8004379534691005000 ≤ (9245067775525654799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9245067775525654799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082P08LogValue.lo = N3.frac (319243278543) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G030082P08LogValue.hi = N3.frac (79810820499) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319243278543 : Int) * (2199023255552 : Int) = (319243278543 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.lo) = N3.frac (319243278543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79810820499 : Int) * (549755813888 : Int) = (79810820499 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.hi) = N3.frac (79810820499) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082P08AtanValue.lo = N3.frac (419041785953) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G030082P08AtanValue.hi = N3.frac (838083571907) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319243278543 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879779977009 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879779977009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9245067775525654799 : Int) * (-1879779977009 : Int) * (17601816743050016737470709760000 : Int) = (-17378693290524262150953890516191 : Int) * 8004379534691005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.lo) - (1 : Rat))) = N3.frac (-17378693290524262150953890516191) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (3437854832626956394037248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (419041785953 : Int) * (3437854832626956394037248 : Int) = (280654376721382890821875 : Int) * 1600875906938201 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082P08AtanValue.lo) = N3.frac (280654376721382890821875) (3437854832626956394037248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (3437854832626956394037248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-17378693290524262150953890516191 : Int) * 3437854832626956394037248 + (280654376721382890821875 : Int) * 17601816743050016737470709760000) * (17601816743050016737470709760000 : Int) = (-15941742881710781749945890516191 : Int) * 17601816743050016737470709760000 * 3437854832626956394037248 := rfl
  have hBridge57 : ((q11EdgeS000G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P08AtanValue.lo)) = N3.frac (-15941742881710781749945890516191) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79810820499 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-469944993389 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.hi) - (1 : Rat)) = N3.frac (-469944993389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9245067775525654799 : Int) * (-469944993389 : Int) * (4400454185762504184367677440000 : Int) = (-4344673314650260780515951123811 : Int) * 8004379534691005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.hi) - (1 : Rat))) = N3.frac (-4344673314650260780515951123811) (4400454185762504184367677440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (838083571907 : Int) * (6875709665253912788074496 : Int) = (561308753443435534365625 : Int) * 1600875906938201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082P08AtanValue.hi) = N3.frac (561308753443435534365625) (6875709665253912788074496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4400454185762504184367677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4344673314650260780515951123811 : Int) * 6875709665253912788074496 + (561308753443435534365625 : Int) * 4400454185762504184367677440000) * (4400454185762504184367677440000 : Int) = (-3985435712446462038521951123811 : Int) * 4400454185762504184367677440000 * 6875709665253912788074496 := rfl
  have hBridge77 : ((q11EdgeS000G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P08AtanValue.hi)) = N3.frac (-3985435712446462038521951123811) (4400454185762504184367677440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17601816743050016737470709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-995813779983 : Int) * 17601816743050016737470709760000 ≤ (-15941742881710781749945890516191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8412350239644959472443440758784 rfl
  have hInt80 : (-15941742881710781749945890516191 : Int) * 1099511627776 < ((-995813779983 : Int)+1) * 17601816743050016737470709760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9189466503405057265027269001215 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P08AtanValue.lo))) = N3.frac (-995813779983) 1099511627776 := root129_rdn_cert (-995813779983 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4400454185762504184367677440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-995813777988 : Int)-1) * 4400454185762504184367677440000 < (-3985435712446462038521951123811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3056367305136169334778745585663 rfl
  have hInt84 : (-3985435712446462038521951123811 : Int) * 1099511627776 ≤ (-995813777988 : Int) * 4400454185762504184367677440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1344086880626334849588931854336 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P08AtanValue.hi))) = N3.frac (-995813777988) 1099511627776 := root129_rup_cert (-995813777988 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082P08.g.lo = N3.frac (-995813779983) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-995813779983 : Int) * 1099511627776 = (-995813779983 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P08AtanValue.lo))) = q11EdgeS000G030082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082P08.g.hi = N3.frac (-248953444497) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-995813777988 : Int) * 274877906944 = (-248953444497 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P08AtanValue.hi))) = q11EdgeS000G030082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082P08.l.lo = N3.frac (319243278543) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319243278543 : Int) * 2199023255552 = (319243278543 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.lo) = q11EdgeS000G030082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082P08.l.hi = N3.frac (79810820499) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79810820499 : Int) * 549755813888 = (79810820499 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P08LogValue.hi) = q11EdgeS000G030082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082P08.a.lo = N3.frac (419041785953) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (419041785953 : Int) * 274877906944 = (419041785953 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G030082P08AtanValue.lo = q11EdgeS000G030082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082P08.a.hi = N3.frac (838083571907) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (838083571907 : Int) * 549755813888 = (838083571907 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G030082P08AtanValue.hi = q11EdgeS000G030082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082P08_exact : edge (q11EdgeS000G030082X - pinnedEdge 8) q11EdgeS000G030082Y = q11EdgeS000G030082P08 := by
  rw [q11EdgeS000G030082P08U_exact]
  exact q11EdgeS000G030082P08AtU_exact

end Li2Lean.P0.Q11Data
end
