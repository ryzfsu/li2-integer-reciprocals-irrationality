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
def q11EdgeS000G030082P04U : Rat := ((13247257542871157299 : Rat) / 8004379534691005000)
def q11EdgeS000G030082P04LogArgument : Rat := ((175673566150141566527651113155600975401 : Rat) / 64070091735380189716260827910025000000)
def q11EdgeS000G030082P04AtanArgument : Rat := ((13247257542871157299 : Rat) / 428641742000000000)
theorem q11EdgeS000G030082P04U_exact : q11EdgeS000G030082X - pinnedEdge 4 = q11EdgeS000G030082P04U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 32 - (24 : Int) * 8004379534691005000) * (8004379534691005000 : Int) = (13247257542871157299 : Int) * 8004379534691005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G030082X - pinnedEdge 4) = N3.frac (13247257542871157299) (8004379534691005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082P04U = N3.frac (13247257542871157299) (8004379534691005000) := rfl
  have hInt9 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13247257542871157299 : Int) * 8004379534691005000 = (13247257542871157299 : Int) * 8004379534691005000 := rfl
  have hBridge12 : (q11EdgeS000G030082X - pinnedEdge 4) = q11EdgeS000G030082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082P04LogArgument_exact : q11EdgeS000G030082P04U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082P04LogArgument := by
  have hBridge1 : q11EdgeS000G030082P04U = N3.frac (13247257542871157299) (8004379534691005000) := rfl
  have hInt2 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13247257542871157299 : Int) * (13247257542871157299 : Int) * (64070091735380189716260827910025000000 : Int) = (175489832407156771963651113155600975401 : Int) * 8004379534691005000 * 8004379534691005000 := rfl
  have hBridge6 : (q11EdgeS000G030082P04U * q11EdgeS000G030082P04U) = N3.frac (175489832407156771963651113155600975401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04U ^ 2) = (q11EdgeS000G030082P04U * q11EdgeS000G030082P04U) := pow_two q11EdgeS000G030082P04U
  have hBridge8 : (q11EdgeS000G030082P04U ^ 2) = N3.frac (175489832407156771963651113155600975401) (64070091735380189716260827910025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((175489832407156771963651113155600975401 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 64070091735380189716260827910025000000) * (64070091735380189716260827910025000000 : Int) = (175673566150141566527651113155600975401 : Int) * 64070091735380189716260827910025000000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082P04U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (175673566150141566527651113155600975401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082P04LogArgument = N3.frac (175673566150141566527651113155600975401) (64070091735380189716260827910025000000) := rfl
  have hInt23 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175673566150141566527651113155600975401 : Int) * 64070091735380189716260827910025000000 = (175673566150141566527651113155600975401 : Int) * 64070091735380189716260827910025000000 := rfl
  have hBridge26 : ((q11EdgeS000G030082P04U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082P04AtanArgument_exact : q11EdgeS000G030082P04U / q11EdgeS000G030082Y = q11EdgeS000G030082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G030082P04U = N3.frac (13247257542871157299) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13247257542871157299 : Int) * 1600875906938201 * (428641742000000000 : Int) = (13247257542871157299 : Int) * 8004379534691005000 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082P04U / q11EdgeS000G030082Y) = N3.frac (13247257542871157299) (428641742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082P04AtanArgument = N3.frac (13247257542871157299) (428641742000000000) := rfl
  have hInt10 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13247257542871157299 : Int) * 428641742000000000 = (13247257542871157299 : Int) * 428641742000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082P04U / q11EdgeS000G030082Y) = q11EdgeS000G030082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082P04LogK : Int := 2
def q11EdgeS000G030082P04LogDown : Rat := ((47105424759 : Rat) / 68719476736)
def q11EdgeS000G030082P04LogUp : Rat := ((753686796145 : Rat) / 1099511627776)
def q11EdgeS000G030082P04LogY : Rat := ((-21614051977 : Rat) / 115824901495)
theorem q11EdgeS000G030082P04LogK_exact : logRed q11EdgeS000G030082P04LogArgument = q11EdgeS000G030082P04LogK := by
  have hBridge1 : q11EdgeS000G030082P04LogArgument = N3.frac (175673566150141566527651113155600975401) (64070091735380189716260827910025000000) := rfl
  have hInt2 : (64070091735380189716260827910025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14380296245811495174711431003909815399 : Int) * 175673566150141566527651113155600975401 + (39429285262005993565088797527529912890 : Int) * 64070091735380189716260827910025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082P04LogArgument.num = (175673566150141566527651113155600975401 : Int) ∧ q11EdgeS000G030082P04LogArgument.den = (64070091735380189716260827910025000000 : Nat) := N3.canonical hInt2 (-14380296245811495174711431003909815399) (39429285262005993565088797527529912890) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 175673566150141566527651113155600975401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (175673566150141566527651113155600975401 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 175673566150141566527651113155600975401 = 127 := N3.log2 hInt5 hInt6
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
  have hInt21 : (175673566150141566527651113155600975401 : Int) * 1 * (256280366941520758865043311640100000000 : Int) = (175673566150141566527651113155600975401 : Int) * 64070091735380189716260827910025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082P04LogArgument / pow2z (2 : Int)) = N3.frac (175673566150141566527651113155600975401) (256280366941520758865043311640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (175673566150141566527651113155600975401 : Int) * 3 ≤ (4 : Int) * 256280366941520758865043311640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498100769315658335877219907093597073797 rfl
  have hBridge42 : (q11EdgeS000G030082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (256280366941520758865043311640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256280366941520758865043311640099999999 rfl
  have hInt45 : (2 : Int) * 256280366941520758865043311640100000000 ≤ (175673566150141566527651113155600975401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14459964567383181852866716186602926203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G030082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 175673566150141566527651113155600975401 : Int) - (Nat.log2 64070091735380189716260827910025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G030082P04LogDown_exact : rdn (q11EdgeS000G030082P04LogArgument / pow2z q11EdgeS000G030082P04LogK) = q11EdgeS000G030082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G030082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P04LogArgument = N3.frac (175673566150141566527651113155600975401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (256280366941520758865043311640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175673566150141566527651113155600975401 : Int) * 1 * (256280366941520758865043311640100000000 : Int) = (175673566150141566527651113155600975401 : Int) * 64070091735380189716260827910025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P04LogArgument / pow2z q11EdgeS000G030082P04LogK) = N3.frac (175673566150141566527651113155600975401) (256280366941520758865043311640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (256280366941520758865043311640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753686796144 : Int) * 256280366941520758865043311640100000000 ≤ (175673566150141566527651113155600975401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193494469594192311710485438912444338176 rfl
  have hInt18 : (175673566150141566527651113155600975401 : Int) * 1099511627776 < ((753686796144 : Int)+1) * 256280366941520758865043311640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62785897347328447154557872727655661823 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082P04LogArgument / pow2z q11EdgeS000G030082P04LogK)) = N3.frac (753686796144) 1099511627776 := root129_rdn_cert (753686796144 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P04LogDown = N3.frac (47105424759) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753686796144 : Int) * 68719476736 = (47105424759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082P04LogArgument / pow2z q11EdgeS000G030082P04LogK)) = q11EdgeS000G030082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P04LogUp_exact : rup (q11EdgeS000G030082P04LogArgument / pow2z q11EdgeS000G030082P04LogK) = q11EdgeS000G030082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G030082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P04LogArgument = N3.frac (175673566150141566527651113155600975401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (256280366941520758865043311640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175673566150141566527651113155600975401 : Int) * 1 * (256280366941520758865043311640100000000 : Int) = (175673566150141566527651113155600975401 : Int) * 64070091735380189716260827910025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P04LogArgument / pow2z q11EdgeS000G030082P04LogK) = N3.frac (175673566150141566527651113155600975401) (256280366941520758865043311640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (256280366941520758865043311640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753686796145 : Int)-1) * 256280366941520758865043311640100000000 < (175673566150141566527651113155600975401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193494469594192311710485438912444338175 rfl
  have hInt18 : (175673566150141566527651113155600975401 : Int) * 1099511627776 ≤ (753686796145 : Int) * 256280366941520758865043311640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62785897347328447154557872727655661824 rfl
  have hBridge19 : (rup (q11EdgeS000G030082P04LogArgument / pow2z q11EdgeS000G030082P04LogK)) = N3.frac (753686796145) 1099511627776 := root129_rup_cert (753686796145 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P04LogUp = N3.frac (753686796145) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753686796145 : Int) * 1099511627776 = (753686796145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082P04LogArgument / pow2z q11EdgeS000G030082P04LogK)) = q11EdgeS000G030082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P04LogY_exact : logCoordinate q11EdgeS000G030082P04LogDown = q11EdgeS000G030082P04LogY := by
  have hBridge1 : q11EdgeS000G030082P04LogDown = N3.frac (47105424759) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((47105424759 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-21614051977 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082P04LogDown - (1 : Rat)) = N3.frac (-21614051977) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((47105424759 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (115824901495 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082P04LogDown + (1 : Rat)) = N3.frac (115824901495) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21614051977 : Int) * 68719476736 * (115824901495 : Int) = (-21614051977 : Int) * 68719476736 * (115824901495 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082P04LogDown - (1 : Rat)) / (q11EdgeS000G030082P04LogDown + (1 : Rat))) = N3.frac (-21614051977) (115824901495) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082P04LogDown = ((q11EdgeS000G030082P04LogDown - (1 : Rat)) / (q11EdgeS000G030082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082P04LogDown = N3.frac (-21614051977) (115824901495) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt23 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21614051977 : Int) * 115824901495 = (-21614051977 : Int) * 115824901495 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082P04LogDown = q11EdgeS000G030082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082P04LogH0 : Rat := ((43528479662429692570522514746961241427173614005274458368370270136596910144035404424803283302633803598831889350116 : Rat) / 43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875)
def q11EdgeS000G030082P04LogH1 : Rat := ((1091785334973959650352367939527908744285800692454803439013382117413125284519876786460032129 : Rat) / 3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875)
def q11EdgeS000G030082P04LogH2 : Rat := ((49027606784186518297095927900431165566013597289466422193805874687776 : Rat) / 239026929002698873214491761478513186232024868414325182474302373421875)
def q11EdgeS000G030082P04LogH3 : Rat := ((18313670352973537264119811520810400768319247183 : Rat) / 124721404460761004952365250118996093505518183125)
def q11EdgeS000G030082P04LogH4 : Rat := ((151773991055371104062036 : Rat) / 1328125372826318870267475)
def q11EdgeS000G030082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P04LogP1 : Rat := ((467167242864457608529 : Rat) / 13415407806326453235025)
def q11EdgeS000G030082P04LogP2 : Rat := ((218245232805579118352104170979677813543841 : Rat) / 179973166610044740191003246924958287886750625)
def q11EdgeS000G030082P04LogP3 : Rat := ((101957023678094070957309872312832749222044851811550357357019889 : Rat) / 2414413424269685588025169307863769557899241095094193762366690640625)
def q11EdgeS000G030082P04LogP4 : Rat := ((47630981642361427807178580892208362532094087571141961994782406183980892295229033281 : Rat) / 32390340699646922959799183165437667233302115692769956603416533865446547978685420937890625)
def q11EdgeS000G030082P04LogP5 : Rat := ((22251634368789583078306186079354356590364947579185971127740997706664703259789620178776192948421810453649 : Rat) / 434529629471616763223732245905549661776781272259402090660836986024289161876957411322434462211197014130869140625)
def q11EdgeS000G030082P04LogP6 : Rat := ((10395234677295435037327718406510299667190854052507259804489944046584298488236169183959586662376174640389763875563947141572321 : Rat) / 5829392183293668784047335169946629310851166807111218899705029304272240302007131977505318715201862737522545554745779588421972900390625)
theorem q11EdgeS000G030082P04LogH6_exact : hsum (q11EdgeS000G030082P04LogY ^ 2) 6 0 = q11EdgeS000G030082P04LogH6 := by
  have hBridge1 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt2 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge6 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge8 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082P04LogH5_exact : hsum (q11EdgeS000G030082P04LogY ^ 2) 5 1 = q11EdgeS000G030082P04LogH5 := by
  have hBridge1 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt2 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge6 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge8 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (467167242864457608529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13415407806326453235025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH6)) = q11EdgeS000G030082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P04LogY ^ 2) 5 0 q11EdgeS000G030082P04LogH6 q11EdgeS000G030082P04LogH5 q11EdgeS000G030082P04LogH6_exact hBridge32
theorem q11EdgeS000G030082P04LogH4_exact : hsum (q11EdgeS000G030082P04LogY ^ 2) 4 2 = q11EdgeS000G030082P04LogH4 := by
  have hBridge1 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt2 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge6 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge8 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P04LogH4 = N3.frac (151773991055371104062036) (1328125372826318870267475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147569485869590985585275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (467167242864457608529 : Int) * (1 : Int) * (147569485869590985585275 : Int) = (467167242864457608529 : Int) * 13415407806326453235025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH5) = N3.frac (467167242864457608529) (147569485869590985585275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147569485869590985585275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1328125372826318870267475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147569485869590985585275 + (467167242864457608529 : Int) * 9) * (1328125372826318870267475 : Int) = (151773991055371104062036 : Int) * 9 * 147569485869590985585275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH5)) = N3.frac (151773991055371104062036) (1328125372826318870267475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1328125372826318870267475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1328125372826318870267475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151773991055371104062036 : Int) * 1328125372826318870267475 = (151773991055371104062036 : Int) * 1328125372826318870267475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH5)) = q11EdgeS000G030082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P04LogY ^ 2) 4 1 q11EdgeS000G030082P04LogH5 q11EdgeS000G030082P04LogH4 q11EdgeS000G030082P04LogH5_exact hBridge32
theorem q11EdgeS000G030082P04LogH3_exact : hsum (q11EdgeS000G030082P04LogY ^ 2) 3 3 = q11EdgeS000G030082P04LogH3 := by
  have hBridge1 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt2 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge6 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge8 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P04LogH3 = N3.frac (18313670352973537264119811520810400768319247183) (124721404460761004952365250118996093505518183125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P04LogH4 = N3.frac (151773991055371104062036) (1328125372826318870267475) := rfl
  have hInt19 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1328125372826318870267475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17817343494394429278909321445570870500788311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (467167242864457608529 : Int) * (151773991055371104062036 : Int) * (17817343494394429278909321445570870500788311875 : Int) = (70903836939872569315784296462790038218705044 : Int) * 13415407806326453235025 * 1328125372826318870267475 := rfl
  have hBridge23 : ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH4) = N3.frac (70903836939872569315784296462790038218705044) (17817343494394429278909321445570870500788311875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17817343494394429278909321445570870500788311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124721404460761004952365250118996093505518183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17817343494394429278909321445570870500788311875 + (70903836939872569315784296462790038218705044 : Int) * 7) * (124721404460761004952365250118996093505518183125 : Int) = (18313670352973537264119811520810400768319247183 : Int) * 7 * 17817343494394429278909321445570870500788311875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH4)) = N3.frac (18313670352973537264119811520810400768319247183) (124721404460761004952365250118996093505518183125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124721404460761004952365250118996093505518183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124721404460761004952365250118996093505518183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18313670352973537264119811520810400768319247183 : Int) * 124721404460761004952365250118996093505518183125 = (18313670352973537264119811520810400768319247183 : Int) * 124721404460761004952365250118996093505518183125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH4)) = q11EdgeS000G030082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P04LogY ^ 2) 3 2 q11EdgeS000G030082P04LogH4 q11EdgeS000G030082P04LogH3 q11EdgeS000G030082P04LogH4_exact hBridge32
theorem q11EdgeS000G030082P04LogH2_exact : hsum (q11EdgeS000G030082P04LogY ^ 2) 2 4 = q11EdgeS000G030082P04LogH2 := by
  have hBridge1 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt2 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge6 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge8 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P04LogH2 = N3.frac (49027606784186518297095927900431165566013597289466422193805874687776) (239026929002698873214491761478513186232024868414325182474302373421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P04LogH3 = N3.frac (18313670352973537264119811520810400768319247183) (124721404460761004952365250118996093505518183125) := rfl
  have hInt19 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124721404460761004952365250118996093505518183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (239026929002698873214491761478513186232024868414325182474302373421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (467167242864457608529 : Int) * (18313670352973537264119811520810400768319247183 : Int) * (239026929002698873214491761478513186232024868414325182474302373421875 : Int) = (1222220983646743654197575604728528319608623606601385698945400003401 : Int) * 13415407806326453235025 * 124721404460761004952365250118996093505518183125 := rfl
  have hBridge23 : ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH3) = N3.frac (1222220983646743654197575604728528319608623606601385698945400003401) (239026929002698873214491761478513186232024868414325182474302373421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (239026929002698873214491761478513186232024868414325182474302373421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (239026929002698873214491761478513186232024868414325182474302373421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 239026929002698873214491761478513186232024868414325182474302373421875 + (1222220983646743654197575604728528319608623606601385698945400003401 : Int) * 5) * (239026929002698873214491761478513186232024868414325182474302373421875 : Int) = (49027606784186518297095927900431165566013597289466422193805874687776 : Int) * 5 * 239026929002698873214491761478513186232024868414325182474302373421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH3)) = N3.frac (49027606784186518297095927900431165566013597289466422193805874687776) (239026929002698873214491761478513186232024868414325182474302373421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (239026929002698873214491761478513186232024868414325182474302373421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239026929002698873214491761478513186232024868414325182474302373421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49027606784186518297095927900431165566013597289466422193805874687776 : Int) * 239026929002698873214491761478513186232024868414325182474302373421875 = (49027606784186518297095927900431165566013597289466422193805874687776 : Int) * 239026929002698873214491761478513186232024868414325182474302373421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH3)) = q11EdgeS000G030082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P04LogY ^ 2) 2 3 q11EdgeS000G030082P04LogH3 q11EdgeS000G030082P04LogH2 q11EdgeS000G030082P04LogH3_exact hBridge32
theorem q11EdgeS000G030082P04LogH1_exact : hsum (q11EdgeS000G030082P04LogY ^ 2) 1 5 = q11EdgeS000G030082P04LogH1 := by
  have hBridge1 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt2 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge6 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge8 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P04LogH1 = N3.frac (1091785334973959650352367939527908744285800692454803439013382117413125284519876786460032129) (3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P04LogH2 = N3.frac (49027606784186518297095927900431165566013597289466422193805874687776) (239026929002698873214491761478513186232024868414325182474302373421875) := rfl
  have hInt19 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (239026929002698873214491761478513186232024868414325182474302373421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (467167242864457608529 : Int) * (49027606784186518297095927900431165566013597289466422193805874687776 : Int) * (3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 : Int) = (22904091885611192678994895068465725586830874593394871100636499853389201223257895509641504 : Int) * 13415407806326453235025 * 239026929002698873214491761478513186232024868414325182474302373421875 := rfl
  have hBridge23 : ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH2) = N3.frac (22904091885611192678994895068465725586830874593394871100636499853389201223257895509641504) (3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 + (22904091885611192678994895068465725586830874593394871100636499853389201223257895509641504 : Int) * 3) * (3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 : Int) = (1091785334973959650352367939527908744285800692454803439013382117413125284519876786460032129 : Int) * 3 * 3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH2)) = N3.frac (1091785334973959650352367939527908744285800692454803439013382117413125284519876786460032129) (3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1091785334973959650352367939527908744285800692454803439013382117413125284519876786460032129 : Int) * 3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 = (1091785334973959650352367939527908744285800692454803439013382117413125284519876786460032129 : Int) * 3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH2)) = q11EdgeS000G030082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P04LogY ^ 2) 1 4 q11EdgeS000G030082P04LogH2 q11EdgeS000G030082P04LogH1 q11EdgeS000G030082P04LogH2_exact hBridge32
theorem q11EdgeS000G030082P04LogH0_exact : hsum (q11EdgeS000G030082P04LogY ^ 2) 0 6 = q11EdgeS000G030082P04LogH0 := by
  have hBridge1 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt2 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge6 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge8 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P04LogH0 = N3.frac (43528479662429692570522514746961241427173614005274458368370270136596910144035404424803283302633803598831889350116) (43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P04LogH1 = N3.frac (1091785334973959650352367939527908744285800692454803439013382117413125284519876786460032129) (3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875) := rfl
  have hInt19 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (467167242864457608529 : Int) * (1091785334973959650352367939527908744285800692454803439013382117413125284519876786460032129 : Int) * (43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 : Int) = (510046344739633011373022402311824911272268051593651392947408520192283118216620703882271543725299199875844428241 : Int) * 13415407806326453235025 * 3206643729265045373020119133378329056096909453584225703738236852679208249889856672851171875 := rfl
  have hBridge23 : ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH1) = N3.frac (510046344739633011373022402311824911272268051593651392947408520192283118216620703882271543725299199875844428241) (43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 + (510046344739633011373022402311824911272268051593651392947408520192283118216620703882271543725299199875844428241 : Int) * 1) * (43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 : Int) = (43528479662429692570522514746961241427173614005274458368370270136596910144035404424803283302633803598831889350116 : Int) * 1 * 43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH1)) = N3.frac (43528479662429692570522514746961241427173614005274458368370270136596910144035404424803283302633803598831889350116) (43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43528479662429692570522514746961241427173614005274458368370270136596910144035404424803283302633803598831889350116 : Int) * 43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 = (43528479662429692570522514746961241427173614005274458368370270136596910144035404424803283302633803598831889350116 : Int) * 43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P04LogY ^ 2) * q11EdgeS000G030082P04LogH1)) = q11EdgeS000G030082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P04LogY ^ 2) 0 5 q11EdgeS000G030082P04LogH1 q11EdgeS000G030082P04LogH0 q11EdgeS000G030082P04LogH1_exact hBridge32
theorem q11EdgeS000G030082P04LogP0_exact : (q11EdgeS000G030082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P04LogP0 := by
  have hBridge1 : q11EdgeS000G030082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082P04LogP1_exact : (q11EdgeS000G030082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P04LogP1 := by
  have hBridge1 : q11EdgeS000G030082P04LogP1 = N3.frac (467167242864457608529) (13415407806326453235025) := rfl
  have hBridge2 : q11EdgeS000G030082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt4 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge8 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge10 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (467167242864457608529 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 1 * 13415407806326453235025 := rfl
  have hBridge15 : (q11EdgeS000G030082P04LogP0 * (q11EdgeS000G030082P04LogY ^ 2)) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (467167242864457608529 : Int) * 13415407806326453235025 = (467167242864457608529 : Int) * 13415407806326453235025 := rfl
  have hBridge19 : (q11EdgeS000G030082P04LogP0 * (q11EdgeS000G030082P04LogY ^ 2)) = q11EdgeS000G030082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P04LogY ^ 2) 0 q11EdgeS000G030082P04LogP0 q11EdgeS000G030082P04LogP1 q11EdgeS000G030082P04LogP0_exact hBridge19
theorem q11EdgeS000G030082P04LogP2_exact : (q11EdgeS000G030082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P04LogP2 := by
  have hBridge1 : q11EdgeS000G030082P04LogP2 = N3.frac (218245232805579118352104170979677813543841) (179973166610044740191003246924958287886750625) := rfl
  have hBridge2 : q11EdgeS000G030082P04LogP1 = N3.frac (467167242864457608529) (13415407806326453235025) := rfl
  have hBridge3 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt4 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge8 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge10 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge9.trans hBridge8
  have hInt11 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179973166610044740191003246924958287886750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (467167242864457608529 : Int) * (467167242864457608529 : Int) * (179973166610044740191003246924958287886750625 : Int) = (218245232805579118352104170979677813543841 : Int) * 13415407806326453235025 * 13415407806326453235025 := rfl
  have hBridge15 : (q11EdgeS000G030082P04LogP1 * (q11EdgeS000G030082P04LogY ^ 2)) = N3.frac (218245232805579118352104170979677813543841) (179973166610044740191003246924958287886750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179973166610044740191003246924958287886750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179973166610044740191003246924958287886750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218245232805579118352104170979677813543841 : Int) * 179973166610044740191003246924958287886750625 = (218245232805579118352104170979677813543841 : Int) * 179973166610044740191003246924958287886750625 := rfl
  have hBridge19 : (q11EdgeS000G030082P04LogP1 * (q11EdgeS000G030082P04LogY ^ 2)) = q11EdgeS000G030082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P04LogY ^ 2) 1 q11EdgeS000G030082P04LogP1 q11EdgeS000G030082P04LogP2 q11EdgeS000G030082P04LogP1_exact hBridge19
theorem q11EdgeS000G030082P04LogP3_exact : (q11EdgeS000G030082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P04LogP3 := by
  have hBridge1 : q11EdgeS000G030082P04LogP3 = N3.frac (101957023678094070957309872312832749222044851811550357357019889) (2414413424269685588025169307863769557899241095094193762366690640625) := rfl
  have hBridge2 : q11EdgeS000G030082P04LogP2 = N3.frac (218245232805579118352104170979677813543841) (179973166610044740191003246924958287886750625) := rfl
  have hBridge3 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt4 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge8 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge10 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge9.trans hBridge8
  have hInt11 : (179973166610044740191003246924958287886750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2414413424269685588025169307863769557899241095094193762366690640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (218245232805579118352104170979677813543841 : Int) * (467167242864457608529 : Int) * (2414413424269685588025169307863769557899241095094193762366690640625 : Int) = (101957023678094070957309872312832749222044851811550357357019889 : Int) * 179973166610044740191003246924958287886750625 * 13415407806326453235025 := rfl
  have hBridge15 : (q11EdgeS000G030082P04LogP2 * (q11EdgeS000G030082P04LogY ^ 2)) = N3.frac (101957023678094070957309872312832749222044851811550357357019889) (2414413424269685588025169307863769557899241095094193762366690640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2414413424269685588025169307863769557899241095094193762366690640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2414413424269685588025169307863769557899241095094193762366690640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101957023678094070957309872312832749222044851811550357357019889 : Int) * 2414413424269685588025169307863769557899241095094193762366690640625 = (101957023678094070957309872312832749222044851811550357357019889 : Int) * 2414413424269685588025169307863769557899241095094193762366690640625 := rfl
  have hBridge19 : (q11EdgeS000G030082P04LogP2 * (q11EdgeS000G030082P04LogY ^ 2)) = q11EdgeS000G030082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P04LogY ^ 2) 2 q11EdgeS000G030082P04LogP2 q11EdgeS000G030082P04LogP3 q11EdgeS000G030082P04LogP2_exact hBridge19
theorem q11EdgeS000G030082P04LogP4_exact : (q11EdgeS000G030082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P04LogP4 := by
  have hBridge1 : q11EdgeS000G030082P04LogP4 = N3.frac (47630981642361427807178580892208362532094087571141961994782406183980892295229033281) (32390340699646922959799183165437667233302115692769956603416533865446547978685420937890625) := rfl
  have hBridge2 : q11EdgeS000G030082P04LogP3 = N3.frac (101957023678094070957309872312832749222044851811550357357019889) (2414413424269685588025169307863769557899241095094193762366690640625) := rfl
  have hBridge3 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt4 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge8 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge10 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge9.trans hBridge8
  have hInt11 : (2414413424269685588025169307863769557899241095094193762366690640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32390340699646922959799183165437667233302115692769956603416533865446547978685420937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101957023678094070957309872312832749222044851811550357357019889 : Int) * (467167242864457608529 : Int) * (32390340699646922959799183165437667233302115692769956603416533865446547978685420937890625 : Int) = (47630981642361427807178580892208362532094087571141961994782406183980892295229033281 : Int) * 2414413424269685588025169307863769557899241095094193762366690640625 * 13415407806326453235025 := rfl
  have hBridge15 : (q11EdgeS000G030082P04LogP3 * (q11EdgeS000G030082P04LogY ^ 2)) = N3.frac (47630981642361427807178580892208362532094087571141961994782406183980892295229033281) (32390340699646922959799183165437667233302115692769956603416533865446547978685420937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32390340699646922959799183165437667233302115692769956603416533865446547978685420937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32390340699646922959799183165437667233302115692769956603416533865446547978685420937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47630981642361427807178580892208362532094087571141961994782406183980892295229033281 : Int) * 32390340699646922959799183165437667233302115692769956603416533865446547978685420937890625 = (47630981642361427807178580892208362532094087571141961994782406183980892295229033281 : Int) * 32390340699646922959799183165437667233302115692769956603416533865446547978685420937890625 := rfl
  have hBridge19 : (q11EdgeS000G030082P04LogP3 * (q11EdgeS000G030082P04LogY ^ 2)) = q11EdgeS000G030082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P04LogY ^ 2) 3 q11EdgeS000G030082P04LogP3 q11EdgeS000G030082P04LogP4 q11EdgeS000G030082P04LogP3_exact hBridge19
theorem q11EdgeS000G030082P04LogP5_exact : (q11EdgeS000G030082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P04LogP5 := by
  have hBridge1 : q11EdgeS000G030082P04LogP5 = N3.frac (22251634368789583078306186079354356590364947579185971127740997706664703259789620178776192948421810453649) (434529629471616763223732245905549661776781272259402090660836986024289161876957411322434462211197014130869140625) := rfl
  have hBridge2 : q11EdgeS000G030082P04LogP4 = N3.frac (47630981642361427807178580892208362532094087571141961994782406183980892295229033281) (32390340699646922959799183165437667233302115692769956603416533865446547978685420937890625) := rfl
  have hBridge3 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt4 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge8 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge10 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge9.trans hBridge8
  have hInt11 : (32390340699646922959799183165437667233302115692769956603416533865446547978685420937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (434529629471616763223732245905549661776781272259402090660836986024289161876957411322434462211197014130869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47630981642361427807178580892208362532094087571141961994782406183980892295229033281 : Int) * (467167242864457608529 : Int) * (434529629471616763223732245905549661776781272259402090660836986024289161876957411322434462211197014130869140625 : Int) = (22251634368789583078306186079354356590364947579185971127740997706664703259789620178776192948421810453649 : Int) * 32390340699646922959799183165437667233302115692769956603416533865446547978685420937890625 * 13415407806326453235025 := rfl
  have hBridge15 : (q11EdgeS000G030082P04LogP4 * (q11EdgeS000G030082P04LogY ^ 2)) = N3.frac (22251634368789583078306186079354356590364947579185971127740997706664703259789620178776192948421810453649) (434529629471616763223732245905549661776781272259402090660836986024289161876957411322434462211197014130869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (434529629471616763223732245905549661776781272259402090660836986024289161876957411322434462211197014130869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (434529629471616763223732245905549661776781272259402090660836986024289161876957411322434462211197014130869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22251634368789583078306186079354356590364947579185971127740997706664703259789620178776192948421810453649 : Int) * 434529629471616763223732245905549661776781272259402090660836986024289161876957411322434462211197014130869140625 = (22251634368789583078306186079354356590364947579185971127740997706664703259789620178776192948421810453649 : Int) * 434529629471616763223732245905549661776781272259402090660836986024289161876957411322434462211197014130869140625 := rfl
  have hBridge19 : (q11EdgeS000G030082P04LogP4 * (q11EdgeS000G030082P04LogY ^ 2)) = q11EdgeS000G030082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P04LogY ^ 2) 4 q11EdgeS000G030082P04LogP4 q11EdgeS000G030082P04LogP5 q11EdgeS000G030082P04LogP4_exact hBridge19
theorem q11EdgeS000G030082P04LogP6_exact : (q11EdgeS000G030082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P04LogP6 := by
  have hBridge1 : q11EdgeS000G030082P04LogP6 = N3.frac (10395234677295435037327718406510299667190854052507259804489944046584298488236169183959586662376174640389763875563947141572321) (5829392183293668784047335169946629310851166807111218899705029304272240302007131977505318715201862737522545554745779588421972900390625) := rfl
  have hBridge2 : q11EdgeS000G030082P04LogP5 = N3.frac (22251634368789583078306186079354356590364947579185971127740997706664703259789620178776192948421810453649) (434529629471616763223732245905549661776781272259402090660836986024289161876957411322434462211197014130869140625) := rfl
  have hBridge3 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hInt4 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge8 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge10 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge9.trans hBridge8
  have hInt11 : (434529629471616763223732245905549661776781272259402090660836986024289161876957411322434462211197014130869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5829392183293668784047335169946629310851166807111218899705029304272240302007131977505318715201862737522545554745779588421972900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22251634368789583078306186079354356590364947579185971127740997706664703259789620178776192948421810453649 : Int) * (467167242864457608529 : Int) * (5829392183293668784047335169946629310851166807111218899705029304272240302007131977505318715201862737522545554745779588421972900390625 : Int) = (10395234677295435037327718406510299667190854052507259804489944046584298488236169183959586662376174640389763875563947141572321 : Int) * 434529629471616763223732245905549661776781272259402090660836986024289161876957411322434462211197014130869140625 * 13415407806326453235025 := rfl
  have hBridge15 : (q11EdgeS000G030082P04LogP5 * (q11EdgeS000G030082P04LogY ^ 2)) = N3.frac (10395234677295435037327718406510299667190854052507259804489944046584298488236169183959586662376174640389763875563947141572321) (5829392183293668784047335169946629310851166807111218899705029304272240302007131977505318715201862737522545554745779588421972900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5829392183293668784047335169946629310851166807111218899705029304272240302007131977505318715201862737522545554745779588421972900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5829392183293668784047335169946629310851166807111218899705029304272240302007131977505318715201862737522545554745779588421972900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10395234677295435037327718406510299667190854052507259804489944046584298488236169183959586662376174640389763875563947141572321 : Int) * 5829392183293668784047335169946629310851166807111218899705029304272240302007131977505318715201862737522545554745779588421972900390625 = (10395234677295435037327718406510299667190854052507259804489944046584298488236169183959586662376174640389763875563947141572321 : Int) * 5829392183293668784047335169946629310851166807111218899705029304272240302007131977505318715201862737522545554745779588421972900390625 := rfl
  have hBridge19 : (q11EdgeS000G030082P04LogP5 * (q11EdgeS000G030082P04LogY ^ 2)) = q11EdgeS000G030082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P04LogY ^ 2) 5 q11EdgeS000G030082P04LogP5 q11EdgeS000G030082P04LogP6 q11EdgeS000G030082P04LogP5_exact hBridge19
def q11EdgeS000G030082P04LogPositive : QI := ⟨((554511128567 : Rat) / 549755813888), ((1109022258653 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082P04LogPositive_exact : logPos q11EdgeS000G030082P04LogArgument q11EdgeS000G030082P04LogK = q11EdgeS000G030082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082P04LogArgument q11EdgeS000G030082P04LogK q11EdgeS000G030082P04LogDown q11EdgeS000G030082P04LogUp q11EdgeS000G030082P04LogY q11EdgeS000G030082P04LogH0 q11EdgeS000G030082P04LogP6 q11EdgeS000G030082P04LogPositive
    q11EdgeS000G030082P04LogDown_exact q11EdgeS000G030082P04LogUp_exact q11EdgeS000G030082P04LogY_exact q11EdgeS000G030082P04LogH0_exact q11EdgeS000G030082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P04LogDown = N3.frac (47105424759) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G030082P04LogUp = N3.frac (753686796145) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082P04LogY = N3.frac (-21614051977) (115824901495) := rfl
  have hBridge7 : q11EdgeS000G030082P04LogH0 = N3.frac (43528479662429692570522514746961241427173614005274458368370270136596910144035404424803283302633803598831889350116) (43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875) := rfl
  have hBridge8 : q11EdgeS000G030082P04LogP6 = N3.frac (10395234677295435037327718406510299667190854052507259804489944046584298488236169183959586662376174640389763875563947141572321) (5829392183293668784047335169946629310851166807111218899705029304272240302007131977505318715201862737522545554745779588421972900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (47105424759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47105424758 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (115824901495 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115824901494 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21614051977 : Int) * 1 < (0 : Int) * 115824901495 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21614051976 rfl
  have hBridge16 : q11EdgeS000G030082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G030082P04LogY) = N3.frac (21614051977) (115824901495) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21614051977) (115824901495))
  have hInt18 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21614051977 : Int) * (43528479662429692570522514746961241427173614005274458368370270136596910144035404424803283302633803598831889350116 : Int) * (4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125 : Int) = (-940826821903542789327404371789569275011376153312937295324477631513936505750779787765913953303383251982362112898519974979332 : Int) * 115824901495 * 43018433317690059559149492344649416515901345953680806975422861616404627025818783720921011758908504398956044921875 := rfl
  have hBridge22 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogH0) = N3.frac (-940826821903542789327404371789569275011376153312937295324477631513936505750779787765913953303383251982362112898519974979332) (4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-940826821903542789327404371789569275011376153312937295324477631513936505750779787765913953303383251982362112898519974979332 : Int) * (4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125 : Int) = (-1881653643807085578654808743579138550022752306625874590648955263027873011501559575531827906606766503964724225797039949958664 : Int) * 1 * 4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogH0)) = N3.frac (-1881653643807085578654808743579138550022752306625874590648955263027873011501559575531827906606766503964724225797039949958664) (4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5829392183293668784047335169946629310851166807111218899705029304272240302007131977505318715201862737522545554745779588421972900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (675188775405712171569439023476317424336616130039470594567717303723420615642945112082018096026835710614059879220080050595956653681303587646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21614051977 : Int) * (10395234677295435037327718406510299667190854052507259804489944046584298488236169183959586662376174640389763875563947141572321 : Int) * (675188775405712171569439023476317424336616130039470594567717303723420615642945112082018096026835710614059879220080050595956653681303587646484375 : Int) = (224683142628176354681628240821133232192508921069913000584088508596694736836819083793468180788034589003813639945196113705224723598528617 : Int) * 115824901495 * 5829392183293668784047335169946629310851166807111218899705029304272240302007131977505318715201862737522545554745779588421972900390625 := rfl
  have hBridge32 : ((-q11EdgeS000G030082P04LogY) * q11EdgeS000G030082P04LogP6) = N3.frac (224683142628176354681628240821133232192508921069913000584088508596694736836819083793468180788034589003813639945196113705224723598528617) (675188775405712171569439023476317424336616130039470594567717303723420615642945112082018096026835710614059879220080050595956653681303587646484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (115824901495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21614051977 : Int) * (-21614051977 : Int) * (13415407806326453235025 : Int) = (467167242864457608529 : Int) * 115824901495 * 115824901495 := rfl
  have hBridge37 : (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) = N3.frac (467167242864457608529) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G030082P04LogY ^ 2) = (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogY) := pow_two q11EdgeS000G030082P04LogY
  have hBridge39 : (q11EdgeS000G030082P04LogY ^ 2) = N3.frac (467167242864457608529) (13415407806326453235025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13415407806326453235025 - (467167242864457608529 : Int) * 1) * (13415407806326453235025 : Int) = (12948240563461995626496 : Int) * 1 * 13415407806326453235025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G030082P04LogY ^ 2)) = N3.frac (12948240563461995626496) (13415407806326453235025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (675188775405712171569439023476317424336616130039470594567717303723420615642945112082018096026835710614059879220080050595956653681303587646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13415407806326453235025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (651676551016188427663641729688964337074712931505842097410512774951537306087146517318918238900657473252008526161039809657489844915404800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12948240563461995626496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (224683142628176354681628240821133232192508921069913000584088508596694736836819083793468180788034589003813639945196113705224723598528617 : Int) * 13415407806326453235025 * (651676551016188427663641729688964337074712931505842097410512774951537306087146517318918238900657473252008526161039809657489844915404800000000000 : Int) = (224683142628176354681628240821133232192508921069913000584088508596694736836819083793468180788034589003813639945196113705224723598528617 : Int) * 675188775405712171569439023476317424336616130039470594567717303723420615642945112082018096026835710614059879220080050595956653681303587646484375 * (12948240563461995626496 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G030082P04LogY) * q11EdgeS000G030082P04LogP6) / ((1 : Rat) - (q11EdgeS000G030082P04LogY ^ 2))) = N3.frac (224683142628176354681628240821133232192508921069913000584088508596694736836819083793468180788034589003813639945196113705224723598528617) (651676551016188427663641729688964337074712931505842097410512774951537306087146517318918238900657473252008526161039809657489844915404800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (651676551016188427663641729688964337074712931505842097410512774951537306087146517318918238900657473252008526161039809657489844915404800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (325838275508094213831820864844482168537356465752921048705256387475768653043573258659459119450328736626004263080519904828744922457702400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (224683142628176354681628240821133232192508921069913000584088508596694736836819083793468180788034589003813639945196113705224723598528617 : Int) * (325838275508094213831820864844482168537356465752921048705256387475768653043573258659459119450328736626004263080519904828744922457702400000000000 : Int) = (224683142628176354681628240821133232192508921069913000584088508596694736836819083793468180788034589003813639945196113705224723598528617 : Int) * 1 * 651676551016188427663641729688964337074712931505842097410512774951537306087146517318918238900657473252008526161039809657489844915404800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G030082P04LogY) * q11EdgeS000G030082P04LogP6) / ((1 : Rat) - (q11EdgeS000G030082P04LogY ^ 2)))) = N3.frac (224683142628176354681628240821133232192508921069913000584088508596694736836819083793468180788034589003813639945196113705224723598528617) (325838275508094213831820864844482168537356465752921048705256387475768653043573258659459119450328736626004263080519904828744922457702400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G030082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G030082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G030082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G030082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753686796145 : Int) * 68719476736 - (47105424759 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G030082P04LogUp - q11EdgeS000G030082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753686796144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (47105424759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (753686796144 : Int) = (1 : Int) * 1099511627776 * (47105424759 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G030082P04LogUp - q11EdgeS000G030082P04LogDown) / q11EdgeS000G030082P04LogDown) = N3.frac (1) (753686796144) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (325838275508094213831820864844482168537356465752921048705256387475768653043573258659459119450328736626004263080519904828744922457702400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2150532618353421811290017707973582312346552673969278921454692157340073110087583507152430188372169661731628136331431371869716488220835840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1881653643807085578654808743579138550022752306625874590648955263027873011501559575531827906606766503964724225797039949958664 : Int) * 325838275508094213831820864844482168537356465752921048705256387475768653043573258659459119450328736626004263080519904828744922457702400000000000 - (224683142628176354681628240821133232192508921069913000584088508596694736836819083793468180788034589003813639945196113705224723598528617 : Int) * 4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125) * (2150532618353421811290017707973582312346552673969278921454692157340073110087583507152430188372169661731628136331431371869716488220835840000000000 : Int) = (-812136802720541241024952516935179143566629623181515863292948238978338528641115192840381607291556806634581347761369161037202197611527357883060917 : Int) * 4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125 * 325838275508094213831820864844482168537356465752921048705256387475768653043573258659459119450328736626004263080519904828744922457702400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P04LogY) * q11EdgeS000G030082P04LogP6) / ((1 : Rat) - (q11EdgeS000G030082P04LogY ^ 2))))) = N3.frac (-812136802720541241024952516935179143566629623181515863292948238978338528641115192840381607291556806634581347761369161037202197611527357883060917) (2150532618353421811290017707973582312346552673969278921454692157340073110087583507152430188372169661731628136331431371869716488220835840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G030082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2150532618353421811290017707973582312346552673969278921454692157340073110087583507152430188372169661731628136331431371869716488220835840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (105006475505538174379395395897147573845046517283656197336654890495120757328495288435177255291609846764239655094308172454576000401408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-812136802720541241024952516935179143566629623181515863292948238978338528641115192840381607291556806634581347761369161037202197611527357883060917 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2150532618353421811290017707973582312346552673969278921454692157340073110087583507152430188372169661731628136331431371869716488220835840000000000) * (105006475505538174379395395897147573845046517283656197336654890495120757328495288435177255291609846764239655094308172454576000401408000000000000000000000 : Int) = (105914767554062558957905237026158991399634184867316009350810923277884995382690522451017525630229818613778068595316343854463926873837997031863603687027647 : Int) * 2150532618353421811290017707973582312346552673969278921454692157340073110087583507152430188372169661731628136331431371869716488220835840000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P04LogY) * q11EdgeS000G030082P04LogP6) / ((1 : Rat) - (q11EdgeS000G030082P04LogY ^ 2))))) + ((q11EdgeS000G030082P04LogK : Rat) * L2.lo)) = N3.frac (105914767554062558957905237026158991399634184867316009350810923277884995382690522451017525630229818613778068595316343854463926873837997031863603687027647) (105006475505538174379395395897147573845046517283656197336654890495120757328495288435177255291609846764239655094308172454576000401408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (325838275508094213831820864844482168537356465752921048705256387475768653043573258659459119450328736626004263080519904828744922457702400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10752663091767109056450088539867911561732763369846394607273460786700365550437917535762150941860848308658140681657156859348582441104179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1881653643807085578654808743579138550022752306625874590648955263027873011501559575531827906606766503964724225797039949958664 : Int) * 325838275508094213831820864844482168537356465752921048705256387475768653043573258659459119450328736626004263080519904828744922457702400000000000 + (224683142628176354681628240821133232192508921069913000584088508596694736836819083793468180788034589003813639945196113705224723598528617 : Int) * 4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125) * (10752663091767109056450088539867911561732763369846394607273460786700365550437917535762150941860848308658140681657156859348582441104179200000000000 : Int) = (-4060683998773618791665123175688431823638354791201990525850483156341851075823723332971848506088884101162623864555145568803067483512805031912415863 : Int) * 4982605801490677189379173076798275258263499496222996300600461832691082401327675446196385757651314210726858083910966845703125 * 325838275508094213831820864844482168537356465752921048705256387475768653043573258659459119450328736626004263080519904828744922457702400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P04LogY) * q11EdgeS000G030082P04LogP6) / ((1 : Rat) - (q11EdgeS000G030082P04LogY ^ 2))))) = N3.frac (-4060683998773618791665123175688431823638354791201990525850483156341851075823723332971848506088884101162623864555145568803067483512805031912415863) (10752663091767109056450088539867911561732763369846394607273460786700365550437917535762150941860848308658140681657156859348582441104179200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10752663091767109056450088539867911561732763369846394607273460786700365550437917535762150941860848308658140681657156859348582441104179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753686796144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10752663091767109056450088539867911561732763369846394607273460786700365550437917535762150941860848308658140681657156859348582441104179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4060683998773618791665123175688431823638354791201990525850483156341851075823723332971848506088884101162623864555145568803067483512805031912415863 : Int) * 753686796144 + (1 : Int) * 10752663091767109056450088539867911561732763369846394607273460786700365550437917535762150941860848308658140681657156859348582441104179200000000000) * (10752663091767109056450088539867911561732763369846394607273460786700365550437917535762150941860848308658140681657156859348582441104179200000000000 : Int) = (-4060683998759352039020948291303580659032773265453025403125956326585712430001120384582152830741473644880948813684150963563580265927448231912415863 : Int) * 10752663091767109056450088539867911561732763369846394607273460786700365550437917535762150941860848308658140681657156859348582441104179200000000000 * 753686796144 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P04LogY) * q11EdgeS000G030082P04LogP6) / ((1 : Rat) - (q11EdgeS000G030082P04LogY ^ 2))))) + ((q11EdgeS000G030082P04LogUp - q11EdgeS000G030082P04LogDown) / q11EdgeS000G030082P04LogDown)) = N3.frac (-4060683998759352039020948291303580659032773265453025403125956326585712430001120384582152830741473644880948813684150963563580265927448231912415863) (10752663091767109056450088539867911561732763369846394607273460786700365550437917535762150941860848308658140681657156859348582441104179200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G030082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10752663091767109056450088539867911561732763369846394607273460786700365550437917535762150941860848308658140681657156859348582441104179200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (105006475505538174379395395897147573845046517283656197336654890495120757328495288435177255291609846764239655094308172454576000401408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4060683998759352039020948291303580659032773265453025403125956326585712430001120384582152830741473644880948813684150963563580265927448231912415863 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 10752663091767109056450088539867911561732763369846394607273460786700365550437917535762150941860848308658140681657156859348582441104179200000000000) * (105006475505538174379395395897147573845046517283656197336654890495120757328495288435177255291609846764239655094308172454576000401408000000000000000000000 : Int) = (105914767699017189486472811435884081994490386308080557558450087292002895796938593751731939075710152826312074718425880360711456204829236008636903363611713 : Int) * 10752663091767109056450088539867911561732763369846394607273460786700365550437917535762150941860848308658140681657156859348582441104179200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P04LogY) * q11EdgeS000G030082P04LogP6) / ((1 : Rat) - (q11EdgeS000G030082P04LogY ^ 2))))) + ((q11EdgeS000G030082P04LogUp - q11EdgeS000G030082P04LogDown) / q11EdgeS000G030082P04LogDown)) + ((q11EdgeS000G030082P04LogK : Rat) * L2.hi)) = N3.frac (105914767699017189486472811435884081994490386308080557558450087292002895796938593751731939075710152826312074718425880360711456204829236008636903363611713) (105006475505538174379395395897147573845046517283656197336654890495120757328495288435177255291609846764239655094308172454576000401408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (105006475505538174379395395897147573845046517283656197336654890495120757328495288435177255291609846764239655094308172454576000401408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109022257134 : Int) * 105006475505538174379395395897147573845046517283656197336654890495120757328495288435177255291609846764239655094308172454576000401408000000000000000000000 ≤ (105914767554062558957905237026158991399634184867316009350810923277884995382690522451017525630229818613778068595316343854463926873837997031863603687027647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45964413903585805685052868864735371251393523150229348770355749404983718301506324317690506031419414446347989322165228811056913379135428733123408085123072 rfl
  have hInt115 : (105914767554062558957905237026158991399634184867316009350810923277884995382690522451017525630229818613778068595316343854463926873837997031863603687027647 : Int) * 1099511627776 < ((1109022257134 : Int)+1) * 105006475505538174379395395897147573845046517283656197336654890495120757328495288435177255291609846764239655094308172454576000401408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59042061601952368694342527032412202593652994133426848566299141090137039026988964117486749260190432317891665772142943643519087022272571266876591914876927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P04LogY) * q11EdgeS000G030082P04LogP6) / ((1 : Rat) - (q11EdgeS000G030082P04LogY ^ 2))))) + ((q11EdgeS000G030082P04LogK : Rat) * L2.lo))) = N3.frac (1109022257134) 1099511627776 := root129_rdn_cert (1109022257134 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (105006475505538174379395395897147573845046517283656197336654890495120757328495288435177255291609846764239655094308172454576000401408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109022258653 : Int)-1) * 105006475505538174379395395897147573845046517283656197336654890495120757328495288435177255291609846764239655094308172454576000401408000000000000000000000 < (105914767699017189486472811435884081994490386308080557558450087292002895796938593751731939075710152826312074718425880360711456204829236008636903363611713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25436362630634106611678621614128453253965128294682254938846907061035672562672798863759873587440240505069090895476411061169754988818812268724167049740287 rfl
  have hInt119 : (105914767699017189486472811435884081994490386308080557558450087292002895796938593751731939075710152826312074718425880360711456204829236008636903363611713 : Int) * 1099511627776 ≤ (1109022258653 : Int) * 105006475505538174379395395897147573845046517283656197336654890495120757328495288435177255291609846764239655094308172454576000401408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79570112874904067767716774283019120591081388988973942397807983434085084765822489571417381704169606259170564198831761393406245412589187731275832950259712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P04LogY) * q11EdgeS000G030082P04LogP6) / ((1 : Rat) - (q11EdgeS000G030082P04LogY ^ 2))))) + ((q11EdgeS000G030082P04LogUp - q11EdgeS000G030082P04LogDown) / q11EdgeS000G030082P04LogDown)) + ((q11EdgeS000G030082P04LogK : Rat) * L2.hi))) = N3.frac (1109022258653) 1099511627776 := root129_rup_cert (1109022258653 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G030082P04LogPositive.lo = N3.frac (554511128567) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G030082P04LogPositive.hi = N3.frac (1109022258653) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109022257134 : Int) * 549755813888 = (554511128567 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P04LogY) * q11EdgeS000G030082P04LogP6) / ((1 : Rat) - (q11EdgeS000G030082P04LogY ^ 2))))) + ((q11EdgeS000G030082P04LogK : Rat) * L2.lo))) = q11EdgeS000G030082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109022258653 : Int) * 1099511627776 = (1109022258653 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G030082P04LogY * q11EdgeS000G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P04LogY) * q11EdgeS000G030082P04LogP6) / ((1 : Rat) - (q11EdgeS000G030082P04LogY ^ 2))))) + ((q11EdgeS000G030082P04LogUp - q11EdgeS000G030082P04LogDown) / q11EdgeS000G030082P04LogDown)) + ((q11EdgeS000G030082P04LogK : Rat) * L2.hi))) = q11EdgeS000G030082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G030082P04LogValue : QI := ⟨((554511128567 : Rat) / 549755813888), ((1109022258653 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G030082P04LogValue_exact : logI q11EdgeS000G030082P04LogArgument = q11EdgeS000G030082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082P04LogArgument q11EdgeS000G030082P04LogK q11EdgeS000G030082P04LogPositive q11EdgeS000G030082P04LogValue q11EdgeS000G030082P04LogK_exact q11EdgeS000G030082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P04LogArgument = N3.frac (175673566150141566527651113155600975401) (64070091735380189716260827910025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt7 : (0 : Int) * 64070091735380189716260827910025000000 < (175673566150141566527651113155600975401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175673566150141566527651113155600975400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P04LogPositive.lo = N3.frac (554511128567) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G030082P04LogPositive.hi = N3.frac (1109022258653) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G030082P04LogValue.lo = N3.frac (554511128567) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G030082P04LogValue.hi = N3.frac (1109022258653) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554511128567 : Int) * 549755813888 = (554511128567 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G030082P04LogPositive.lo = q11EdgeS000G030082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109022258653 : Int) * 1099511627776 = (1109022258653 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G030082P04LogPositive.hi = q11EdgeS000G030082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082P04AtanMagnitude : Rat := ((13247257542871157299 : Rat) / 428641742000000000)
def q11EdgeS000G030082P04AtanReduced : Rat := ((428641742000000000 : Rat) / 13247257542871157299)
def q11EdgeS000G030082P04AtanRatio : Rat := ((428641742000000000 : Rat) / 13247257542871157299)
def q11EdgeS000G030082P04AtanDown : Rat := ((35576916803 : Rat) / 1099511627776)
def q11EdgeS000G030082P04AtanUp : Rat := ((8894229201 : Rat) / 274877906944)
def q11EdgeS000G030082P04AtanIndex : Nat := 0
theorem q11EdgeS000G030082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082P04AtanArgument = q11EdgeS000G030082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082P04AtanArgument = N3.frac (13247257542871157299) (428641742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (0 : Int) * 428641742000000000 ≤ (13247257542871157299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13247257542871157299 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082P04AtanMagnitude = N3.frac (13247257542871157299) (428641742000000000) := rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13247257542871157299 : Int) * 428641742000000000 = (13247257542871157299 : Int) * 428641742000000000 := rfl
  have hBridge11 : q11EdgeS000G030082P04AtanArgument = q11EdgeS000G030082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082P04AtanMagnitude = q11EdgeS000G030082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G030082P04AtanMagnitude = N3.frac (13247257542871157299) (428641742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (1 : Int) * 428641742000000000 < (13247257542871157299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12818615800871157298 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13247257542871157299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13247257542871157299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 428641742000000000 * (13247257542871157299 : Int) = (428641742000000000 : Int) * 1 * (13247257542871157299 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082P04AtanMagnitude) = N3.frac (428641742000000000) (13247257542871157299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082P04AtanReduced = N3.frac (428641742000000000) (13247257542871157299) := rfl
  have hInt14 : (13247257542871157299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (13247257542871157299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (428641742000000000 : Int) * 13247257542871157299 = (428641742000000000 : Int) * 13247257542871157299 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082P04AtanMagnitude) = q11EdgeS000G030082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082P04AtanIndex_exact : atIdx q11EdgeS000G030082P04AtanReduced = q11EdgeS000G030082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G030082P04AtanReduced = N3.frac (428641742000000000) (13247257542871157299) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (13247257542871157299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13247257542871157298 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (428641742000000000 : Int) * 8 < (1 : Int) * 13247257542871157299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9818123606871157298 rfl
  have hBridge13 : q11EdgeS000G030082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082P04AtanIndex]
theorem q11EdgeS000G030082P04AtanRatio_exact : (q11EdgeS000G030082P04AtanReduced - (q11EdgeS000G030082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082P04AtanReduced * ((q11EdgeS000G030082P04AtanIndex : Rat) / 4)) = q11EdgeS000G030082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G030082P04AtanReduced = N3.frac (428641742000000000) (13247257542871157299) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13247257542871157299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13247257542871157299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((428641742000000000 : Int) * 1 - (0 : Int) * 13247257542871157299) * (13247257542871157299 : Int) = (428641742000000000 : Int) * 13247257542871157299 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082P04AtanReduced - ((q11EdgeS000G030082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (428641742000000000) (13247257542871157299) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13247257542871157299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428641742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13247257542871157299 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082P04AtanReduced * ((q11EdgeS000G030082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082P04AtanReduced * ((q11EdgeS000G030082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13247257542871157299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13247257542871157299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (428641742000000000 : Int) * 1 * (13247257542871157299 : Int) = (428641742000000000 : Int) * 13247257542871157299 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P04AtanReduced - ((q11EdgeS000G030082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P04AtanReduced * ((q11EdgeS000G030082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (428641742000000000) (13247257542871157299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082P04AtanRatio = N3.frac (428641742000000000) (13247257542871157299) := rfl
  have hInt35 : (13247257542871157299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13247257542871157299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (428641742000000000 : Int) * 13247257542871157299 = (428641742000000000 : Int) * 13247257542871157299 := rfl
  have hBridge38 : ((q11EdgeS000G030082P04AtanReduced - ((q11EdgeS000G030082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P04AtanReduced * ((q11EdgeS000G030082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082P04AtanDown_exact : rdn q11EdgeS000G030082P04AtanRatio = q11EdgeS000G030082P04AtanDown := by
  have hBridge1 : q11EdgeS000G030082P04AtanRatio = N3.frac (428641742000000000) (13247257542871157299) := rfl
  have hInt2 : 0 < (13247257542871157299 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35576916803 : Int) * 13247257542871157299 ≤ (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8518856817150804903 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 < ((35576916803 : Int)+1) * 13247257542871157299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4728400725720352395 rfl
  have hBridge5 : (rdn q11EdgeS000G030082P04AtanRatio) = N3.frac (35576916803) 1099511627776 := root129_rdn_cert (35576916803 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35576916803 : Int) * 1099511627776 = (35576916803 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082P04AtanRatio) = q11EdgeS000G030082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082P04AtanUp_exact : rup q11EdgeS000G030082P04AtanRatio = q11EdgeS000G030082P04AtanUp := by
  have hBridge1 : q11EdgeS000G030082P04AtanRatio = N3.frac (428641742000000000) (13247257542871157299) := rfl
  have hInt2 : 0 < (13247257542871157299 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35576916804 : Int)-1) * 13247257542871157299 < (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8518856817150804902 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 ≤ (35576916804 : Int) * 13247257542871157299 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4728400725720352396 rfl
  have hBridge5 : (rup q11EdgeS000G030082P04AtanRatio) = N3.frac (35576916804) 1099511627776 := root129_rup_cert (35576916804 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P04AtanUp = N3.frac (8894229201) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35576916804 : Int) * 274877906944 = (8894229201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082P04AtanRatio) = q11EdgeS000G030082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082P04AtanH0 : Rat := ((8944375181515835466862866129506281137296904885824014844183650579314878865638504446698300431334874571821718034683708800460173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G030082P04AtanH1 : Rat := ((2465516408961361422058309236028196201469580191398824834181174247725770564455708265558231435637486363 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G030082P04AtanH2 : Rat := ((1223510086396999905757766878934683882412857439938199230850038197423197727613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G030082P04AtanH3 : Rat := ((144570940860348627878469111255205457680048419845359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G030082P04AtanH4 : Rat := ((13286792562678052668100655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G030082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P04AtanP1 : Rat := ((1265717009207583740809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G030082P04AtanP2 : Rat := ((1602039547397390624110688450010258091974481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G030082P04AtanP3 : Rat := ((2027728704564096357326731475716149788825466364802954546946295129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G030082P04AtanP4 : Rat := ((2566530711425236200022588512756214518490354225707464197933618711339856911501155219361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G030082P04AtanP5 : Rat := ((3248501576104562136189951071130647280283233170723266923138979988584017452475425330522546867408911362603049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G030082P04AtanP6 : Rat := ((4111683699313188367464712939969119285774054769304155227284032530500021661785857453126425595332352395274811980271887339169126641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G030082P04AtanH6_exact : hsum (-q11EdgeS000G030082P04AtanDown ^ 2) 6 0 = q11EdgeS000G030082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge8 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (-1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082P04AtanH5_exact : hsum (-q11EdgeS000G030082P04AtanDown ^ 2) 5 1 = q11EdgeS000G030082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge8 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (-1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1265717009207583740809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH6)) = q11EdgeS000G030082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P04AtanDown ^ 2) 5 0 q11EdgeS000G030082P04AtanH6 q11EdgeS000G030082P04AtanH5 q11EdgeS000G030082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_31ae2bd99adff794 : q11EdgeS000G030082P04AtanH4 = N3.frac (13286792562678052668100655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanH4_exact : hsum (-q11EdgeS000G030082P04AtanDown ^ 2) 4 2 = q11EdgeS000G030082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge8 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (-1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P04AtanH4 = N3.frac (13286792562678052668100655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31ae2bd99adff794
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1265717009207583740809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1265717009207583740809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH5) = N3.frac (-1265717009207583740809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1265717009207583740809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286792562678052668100655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH5)) = N3.frac (13286792562678052668100655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286792562678052668100655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286792562678052668100655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH5)) = q11EdgeS000G030082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P04AtanDown ^ 2) 4 1 q11EdgeS000G030082P04AtanH5 q11EdgeS000G030082P04AtanH4 q11EdgeS000G030082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d2ad0eb52f2286cd : q11EdgeS000G030082P04AtanH3 = N3.frac (144570940860348627878469111255205457680048419845359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanH3_exact : hsum (-q11EdgeS000G030082P04AtanDown ^ 2) 3 3 = q11EdgeS000G030082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge8 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (-1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P04AtanH3 = N3.frac (144570940860348627878469111255205457680048419845359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d2ad0eb52f2286cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P04AtanH4 = N3.frac (13286792562678052668100655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31ae2bd99adff794
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1265717009207583740809 : Int) * (13286792562678052668100655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-16817319344394431956526740529508752269843129895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH4) = N3.frac (-16817319344394431956526740529508752269843129895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-16817319344394431956526740529508752269843129895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144570940860348627878469111255205457680048419845359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH4)) = N3.frac (144570940860348627878469111255205457680048419845359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144570940860348627878469111255205457680048419845359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144570940860348627878469111255205457680048419845359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH4)) = q11EdgeS000G030082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P04AtanDown ^ 2) 3 2 q11EdgeS000G030082P04AtanH4 q11EdgeS000G030082P04AtanH3 q11EdgeS000G030082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a8a34524cee7a2d : q11EdgeS000G030082P04AtanH2 = N3.frac (1223510086396999905757766878934683882412857439938199230850038197423197727613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanH2_exact : hsum (-q11EdgeS000G030082P04AtanDown ^ 2) 2 4 = q11EdgeS000G030082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge8 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (-1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P04AtanH2 = N3.frac (1223510086396999905757766878934683882412857439938199230850038197423197727613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a8a34524cee7a2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P04AtanH3 = N3.frac (144570940860348627878469111255205457680048419845359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d2ad0eb52f2286cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1265717009207583740809 : Int) * (144570940860348627878469111255205457680048419845359 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-182985898884086928691657816031729811117780119320941425646980014517555431 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH3) = N3.frac (-182985898884086928691657816031729811117780119320941425646980014517555431) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-182985898884086928691657816031729811117780119320941425646980014517555431 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223510086396999905757766878934683882412857439938199230850038197423197727613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH3)) = N3.frac (1223510086396999905757766878934683882412857439938199230850038197423197727613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223510086396999905757766878934683882412857439938199230850038197423197727613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223510086396999905757766878934683882412857439938199230850038197423197727613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH3)) = q11EdgeS000G030082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P04AtanDown ^ 2) 2 3 q11EdgeS000G030082P04AtanH3 q11EdgeS000G030082P04AtanH2 q11EdgeS000G030082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bd486430192c7a93 : q11EdgeS000G030082P04AtanH1 = N3.frac (2465516408961361422058309236028196201469580191398824834181174247725770564455708265558231435637486363) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanH1_exact : hsum (-q11EdgeS000G030082P04AtanDown ^ 2) 1 5 = q11EdgeS000G030082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge8 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (-1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P04AtanH1 = N3.frac (2465516408961361422058309236028196201469580191398824834181174247725770564455708265558231435637486363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd486430192c7a93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P04AtanH2 = N3.frac (1223510086396999905757766878934683882412857439938199230850038197423197727613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a8a34524cee7a2d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1265717009207583740809 : Int) * (1223510086396999905757766878934683882412857439938199230850038197423197727613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1548617527289723107940834597636490896543531923109115107658809308893218820931569718289774774258917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH2) = N3.frac (-1548617527289723107940834597636490896543531923109115107658809308893218820931569718289774774258917) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1548617527289723107940834597636490896543531923109115107658809308893218820931569718289774774258917 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465516408961361422058309236028196201469580191398824834181174247725770564455708265558231435637486363 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH2)) = N3.frac (2465516408961361422058309236028196201469580191398824834181174247725770564455708265558231435637486363) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465516408961361422058309236028196201469580191398824834181174247725770564455708265558231435637486363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465516408961361422058309236028196201469580191398824834181174247725770564455708265558231435637486363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH2)) = q11EdgeS000G030082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P04AtanDown ^ 2) 1 4 q11EdgeS000G030082P04AtanH2 q11EdgeS000G030082P04AtanH1 q11EdgeS000G030082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_98a8fb33a6775e3e : q11EdgeS000G030082P04AtanH0 = N3.frac (8944375181515835466862866129506281137296904885824014844183650579314878865638504446698300431334874571821718034683708800460173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanH0_exact : hsum (-q11EdgeS000G030082P04AtanDown ^ 2) 0 6 = q11EdgeS000G030082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge8 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (-1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P04AtanH0 = N3.frac (8944375181515835466862866129506281137296904885824014844183650579314878865638504446698300431334874571821718034683708800460173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98a8fb33a6775e3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P04AtanH1 = N3.frac (2465516408961361422058309236028196201469580191398824834181174247725770564455708265558231435637486363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd486430192c7a93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1265717009207583740809 : Int) * (2465516408961361422058309236028196201469580191398824834181174247725770564455708265558231435637486363 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3120646055302796294893801484155007255525686329244627774584091098465144649850292693420717780803014103686456201861264087667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH1) = N3.frac (-3120646055302796294893801484155007255525686329244627774584091098465144649850292693420717780803014103686456201861264087667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3120646055302796294893801484155007255525686329244627774584091098465144649850292693420717780803014103686456201861264087667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944375181515835466862866129506281137296904885824014844183650579314878865638504446698300431334874571821718034683708800460173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH1)) = N3.frac (8944375181515835466862866129506281137296904885824014844183650579314878865638504446698300431334874571821718034683708800460173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944375181515835466862866129506281137296904885824014844183650579314878865638504446698300431334874571821718034683708800460173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944375181515835466862866129506281137296904885824014844183650579314878865638504446698300431334874571821718034683708800460173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P04AtanDown ^ 2)) * q11EdgeS000G030082P04AtanH1)) = q11EdgeS000G030082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P04AtanDown ^ 2) 0 5 q11EdgeS000G030082P04AtanH1 q11EdgeS000G030082P04AtanH0 q11EdgeS000G030082P04AtanH1_exact hBridge33
theorem q11EdgeS000G030082P04AtanP0_exact : (q11EdgeS000G030082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G030082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c82172396eebebc5 : q11EdgeS000G030082P04AtanP1 = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanP1_exact : (q11EdgeS000G030082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G030082P04AtanP1 = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c82172396eebebc5
  have hBridge2 : q11EdgeS000G030082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge10 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1265717009207583740809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P04AtanP0 * (q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1265717009207583740809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1265717009207583740809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P04AtanP0 * (q11EdgeS000G030082P04AtanDown ^ 2)) = q11EdgeS000G030082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P04AtanDown ^ 2) 0 q11EdgeS000G030082P04AtanP0 q11EdgeS000G030082P04AtanP1 q11EdgeS000G030082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_821911817df54106 : q11EdgeS000G030082P04AtanP2 = N3.frac (1602039547397390624110688450010258091974481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanP2_exact : (q11EdgeS000G030082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G030082P04AtanP2 = N3.frac (1602039547397390624110688450010258091974481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_821911817df54106
  have hBridge2 : q11EdgeS000G030082P04AtanP1 = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c82172396eebebc5
  have hBridge3 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge10 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1265717009207583740809 : Int) * (1265717009207583740809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1602039547397390624110688450010258091974481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P04AtanP1 * (q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (1602039547397390624110688450010258091974481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1602039547397390624110688450010258091974481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1602039547397390624110688450010258091974481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P04AtanP1 * (q11EdgeS000G030082P04AtanDown ^ 2)) = q11EdgeS000G030082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P04AtanDown ^ 2) 1 q11EdgeS000G030082P04AtanP1 q11EdgeS000G030082P04AtanP2 q11EdgeS000G030082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2fecde96595110ea : q11EdgeS000G030082P04AtanP3 = N3.frac (2027728704564096357326731475716149788825466364802954546946295129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanP3_exact : (q11EdgeS000G030082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G030082P04AtanP3 = N3.frac (2027728704564096357326731475716149788825466364802954546946295129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fecde96595110ea
  have hBridge2 : q11EdgeS000G030082P04AtanP2 = N3.frac (1602039547397390624110688450010258091974481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_821911817df54106
  have hBridge3 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge10 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1602039547397390624110688450010258091974481 : Int) * (1265717009207583740809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2027728704564096357326731475716149788825466364802954546946295129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P04AtanP2 * (q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (2027728704564096357326731475716149788825466364802954546946295129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2027728704564096357326731475716149788825466364802954546946295129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2027728704564096357326731475716149788825466364802954546946295129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P04AtanP2 * (q11EdgeS000G030082P04AtanDown ^ 2)) = q11EdgeS000G030082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P04AtanDown ^ 2) 2 q11EdgeS000G030082P04AtanP2 q11EdgeS000G030082P04AtanP3 q11EdgeS000G030082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3ac3ef0c9ad1669b : q11EdgeS000G030082P04AtanP4 = N3.frac (2566530711425236200022588512756214518490354225707464197933618711339856911501155219361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanP4_exact : (q11EdgeS000G030082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G030082P04AtanP4 = N3.frac (2566530711425236200022588512756214518490354225707464197933618711339856911501155219361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ac3ef0c9ad1669b
  have hBridge2 : q11EdgeS000G030082P04AtanP3 = N3.frac (2027728704564096357326731475716149788825466364802954546946295129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fecde96595110ea
  have hBridge3 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge10 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2027728704564096357326731475716149788825466364802954546946295129 : Int) * (1265717009207583740809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2566530711425236200022588512756214518490354225707464197933618711339856911501155219361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P04AtanP3 * (q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (2566530711425236200022588512756214518490354225707464197933618711339856911501155219361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2566530711425236200022588512756214518490354225707464197933618711339856911501155219361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2566530711425236200022588512756214518490354225707464197933618711339856911501155219361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P04AtanP3 * (q11EdgeS000G030082P04AtanDown ^ 2)) = q11EdgeS000G030082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P04AtanDown ^ 2) 3 q11EdgeS000G030082P04AtanP3 q11EdgeS000G030082P04AtanP4 q11EdgeS000G030082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f626b2d051f5335b : q11EdgeS000G030082P04AtanP5 = N3.frac (3248501576104562136189951071130647280283233170723266923138979988584017452475425330522546867408911362603049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanP5_exact : (q11EdgeS000G030082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G030082P04AtanP5 = N3.frac (3248501576104562136189951071130647280283233170723266923138979988584017452475425330522546867408911362603049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f626b2d051f5335b
  have hBridge2 : q11EdgeS000G030082P04AtanP4 = N3.frac (2566530711425236200022588512756214518490354225707464197933618711339856911501155219361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ac3ef0c9ad1669b
  have hBridge3 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge10 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2566530711425236200022588512756214518490354225707464197933618711339856911501155219361 : Int) * (1265717009207583740809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3248501576104562136189951071130647280283233170723266923138979988584017452475425330522546867408911362603049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P04AtanP4 * (q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (3248501576104562136189951071130647280283233170723266923138979988584017452475425330522546867408911362603049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3248501576104562136189951071130647280283233170723266923138979988584017452475425330522546867408911362603049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3248501576104562136189951071130647280283233170723266923138979988584017452475425330522546867408911362603049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P04AtanP4 * (q11EdgeS000G030082P04AtanDown ^ 2)) = q11EdgeS000G030082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P04AtanDown ^ 2) 4 q11EdgeS000G030082P04AtanP4 q11EdgeS000G030082P04AtanP5 q11EdgeS000G030082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6b6eae50af849299 : q11EdgeS000G030082P04AtanP6 = N3.frac (4111683699313188367464712939969119285774054769304155227284032530500021661785857453126425595332352395274811980271887339169126641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanP6_exact : (q11EdgeS000G030082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G030082P04AtanP6 = N3.frac (4111683699313188367464712939969119285774054769304155227284032530500021661785857453126425595332352395274811980271887339169126641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6b6eae50af849299
  have hBridge2 : q11EdgeS000G030082P04AtanP5 = N3.frac (3248501576104562136189951071130647280283233170723266923138979988584017452475425330522546867408911362603049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f626b2d051f5335b
  have hBridge3 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35576916803 : Int) * (35576916803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1265717009207583740809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P04AtanDown ^ 2) = (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanDown) := pow_two q11EdgeS000G030082P04AtanDown
  have hBridge10 : (q11EdgeS000G030082P04AtanDown ^ 2) = N3.frac (1265717009207583740809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3248501576104562136189951071130647280283233170723266923138979988584017452475425330522546867408911362603049 : Int) * (1265717009207583740809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4111683699313188367464712939969119285774054769304155227284032530500021661785857453126425595332352395274811980271887339169126641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P04AtanP5 * (q11EdgeS000G030082P04AtanDown ^ 2)) = N3.frac (4111683699313188367464712939969119285774054769304155227284032530500021661785857453126425595332352395274811980271887339169126641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4111683699313188367464712939969119285774054769304155227284032530500021661785857453126425595332352395274811980271887339169126641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4111683699313188367464712939969119285774054769304155227284032530500021661785857453126425595332352395274811980271887339169126641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P04AtanP5 * (q11EdgeS000G030082P04AtanDown ^ 2)) = q11EdgeS000G030082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P04AtanDown ^ 2) 5 q11EdgeS000G030082P04AtanP5 q11EdgeS000G030082P04AtanP6 q11EdgeS000G030082P04AtanP5_exact hBridge19
def q11EdgeS000G030082P04AtanSeries : QI := ⟨((5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477 : Rat) / (45045 * 2 ^ 520)), ((5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G030082P04AtanShifted : QI := ⟨((5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477 : Rat) / (45045 * 2 ^ 520)), ((5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G030082P04AtanPositive : QI := ⟨((4536887109459440250780338755391259990332888584897176506161204429352776067034887728874976369816347839059079215737563091371243084040811453847257603287293221306728390349017093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4536887109462122348505935630139045714387584700509257311104955202995382588193375053446950666395908820577149211823703357027723204742983749256747496970549807823674295896367655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G030082P04AtanValue : QI := ⟨((1691544317647 : Rat) / 1099511627776), ((1691544317649 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_43931d2502f29cbb : q11EdgeS000G030082P04AtanSeries.lo = N3.frac (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0449e31773bd696c : q11EdgeS000G030082P04AtanSeries.hi = N3.frac (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanSeries_exact : atser q11EdgeS000G030082P04AtanRatio = q11EdgeS000G030082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082P04AtanRatio q11EdgeS000G030082P04AtanDown q11EdgeS000G030082P04AtanUp q11EdgeS000G030082P04AtanH0 q11EdgeS000G030082P04AtanP6 q11EdgeS000G030082P04AtanSeries
    q11EdgeS000G030082P04AtanDown_exact q11EdgeS000G030082P04AtanUp_exact q11EdgeS000G030082P04AtanH0_exact q11EdgeS000G030082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P04AtanDown = N3.frac (35576916803) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082P04AtanUp = N3.frac (8894229201) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G030082P04AtanH0 = N3.frac (8944375181515835466862866129506281137296904885824014844183650579314878865638504446698300431334874571821718034683708800460173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98a8fb33a6775e3e
  have hBridge7 : q11EdgeS000G030082P04AtanP6 = N3.frac (4111683699313188367464712939969119285774054769304155227284032530500021661785857453126425595332352395274811980271887339169126641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6b6eae50af849299
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35576916803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35576916803 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (35576916803 : Int) * (8944375181515835466862866129506281137296904885824014844183650579314878865638504446698300431334874571821718034683708800460173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (318213291687606901831616851699571587487540205432365190210958745113108198142844088173530982487099846874141510668466976413450502935986919 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanH0) = N3.frac (318213291687606901831616851699571587487540205432365190210958745113108198142844088173530982487099846874141510668466976413450502935986919) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35576916803 : Int) * (4111683699313188367464712939969119285774054769304155227284032530500021661785857453126425595332352395274811980271887339169126641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (146281028890716570789959484303558890219166327983499288723281580987944830651053255011896315645908846300969756143600613185409061653027848723 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanP6) = N3.frac (146281028890716570789959484303558890219166327983499288723281580987944830651053255011896315645908846300969756143600613185409061653027848723) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (146281028890716570789959484303558890219166327983499288723281580987944830651053255011896315645908846300969756143600613185409061653027848723 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (146281028890716570789959484303558890219166327983499288723281580987944830651053255011896315645908846300969756143600613185409061653027848723 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanP6) / (13 : Rat)) = N3.frac (146281028890716570789959484303558890219166327983499288723281580987944830651053255011896315645908846300969756143600613185409061653027848723) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((318213291687606901831616851699571587487540205432365190210958745113108198142844088173530982487099846874141510668466976413450502935986919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (146281028890716570789959484303558890219166327983499288723281580987944830651053255011896315645908846300969756143600613185409061653027848723 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanH0) - ((q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanP6) / (13 : Rat))) = N3.frac (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((318213291687606901831616851699571587487540205432365190210958745113108198142844088173530982487099846874141510668466976413450502935986919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (146281028890716570789959484303558890219166327983499288723281580987944830651053255011896315645908846300969756143600613185409061653027848723 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5001051438054220104872147110606004695351387206915305014076493998589385462058730571241718461967914021851789013072805854246011932411819411204419476022020754477867 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanH0) + ((q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanP6) / (13 : Rat))) = N3.frac (5001051438054220104872147110606004695351387206915305014076493998589385462058730571241718461967914021851789013072805854246011932411819411204419476022020754477867) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8894229201 : Int) * 1099511627776 - (35576916803 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G030082P04AtanUp - q11EdgeS000G030082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5001051438054220104872147110606004695351387206915305014076493998589385462058730571241718461967914021851789013072805854246011932411819411204419476022020754477867 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanH0) + ((q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P04AtanUp - q11EdgeS000G030082P04AtanDown)) = N3.frac (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082P04AtanSeries.lo = N3.frac (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43931d2502f29cbb
  have hBridge52 : q11EdgeS000G030082P04AtanSeries.hi = N3.frac (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0449e31773bd696c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanH0) - ((q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanP6) / (13 : Rat))) = q11EdgeS000G030082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanH0) + ((q11EdgeS000G030082P04AtanDown * q11EdgeS000G030082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P04AtanUp - q11EdgeS000G030082P04AtanDown)) = q11EdgeS000G030082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c93ffaafa40d6080 : q11EdgeS000G030082P04AtanShifted.lo = N3.frac (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_728e971a7582a8d4 : q11EdgeS000G030082P04AtanShifted.hi = N3.frac (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanShifted_exact : atanS q11EdgeS000G030082P04AtanReduced = q11EdgeS000G030082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082P04AtanReduced q11EdgeS000G030082P04AtanRatio q11EdgeS000G030082P04AtanIndex q11EdgeS000G030082P04AtanSeries q11EdgeS000G030082P04AtanShifted
    q11EdgeS000G030082P04AtanIndex_exact q11EdgeS000G030082P04AtanRatio_exact q11EdgeS000G030082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P04AtanSeries.lo = N3.frac (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43931d2502f29cbb
  have hBridge5 : q11EdgeS000G030082P04AtanSeries.hi = N3.frac (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0449e31773bd696c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082P04AtanSeries.lo) = N3.frac (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082P04AtanSeries.hi) = N3.frac (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082P04AtanShifted.lo = N3.frac (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c93ffaafa40d6080
  have hBridge17 : q11EdgeS000G030082P04AtanShifted.hi = N3.frac (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_728e971a7582a8d4
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082P04AtanSeries.lo) = q11EdgeS000G030082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082P04AtanSeries.hi) = q11EdgeS000G030082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d717dca4b6bdf697 : q11EdgeS000G030082P04AtanPositive.lo = N3.frac (4536887109459440250780338755391259990332888584897176506161204429352776067034887728874976369816347839059079215737563091371243084040811453847257603287293221306728390349017093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3a2d607475e6b3a : q11EdgeS000G030082P04AtanPositive.hi = N3.frac (4536887109462122348505935630139045714387584700509257311104955202995382588193375053446950666395908820577149211823703357027723204742983749256747496970549807823674295896367655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P04AtanPositive_exact : atanP q11EdgeS000G030082P04AtanMagnitude = q11EdgeS000G030082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082P04AtanMagnitude q11EdgeS000G030082P04AtanReduced q11EdgeS000G030082P04AtanShifted q11EdgeS000G030082P04AtanPositive
    q11EdgeS000G030082P04AtanReduced_exact q11EdgeS000G030082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P04AtanMagnitude = N3.frac (13247257542871157299) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (1 : Int) * 428641742000000000 < (13247257542871157299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12818615800871157298 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082P04AtanShifted.lo = N3.frac (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c93ffaafa40d6080
  have hBridge24 : q11EdgeS000G030082P04AtanShifted.hi = N3.frac (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_728e971a7582a8d4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5001051438194839268321130980668588742567420383157750617412837624079836187305055441216854804326233210264284008913700258358375693740144865268893016833642595455787 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4536887109459440250780338755391259990332888584897176506161204429352776067034887728874976369816347839059079215737563091371243084040811453847257603287293221306728390349017093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P04AtanShifted.hi) = N3.frac (4536887109459440250780338755391259990332888584897176506161204429352776067034887728874976369816347839059079215737563091371243084040811453847257603287293221306728390349017093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5001051438054220103858419580393338859776967980691641904857671345663735391206389214995260785556114964619347545646657549380291522336667161829534678766537762827477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4536887109462122348505935630139045714387584700509257311104955202995382588193375053446950666395908820577149211823703357027723204742983749256747496970549807823674295896367655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P04AtanShifted.lo) = N3.frac (4536887109462122348505935630139045714387584700509257311104955202995382588193375053446950666395908820577149211823703357027723204742983749256747496970549807823674295896367655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082P04AtanPositive.lo = N3.frac (4536887109459440250780338755391259990332888584897176506161204429352776067034887728874976369816347839059079215737563091371243084040811453847257603287293221306728390349017093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d717dca4b6bdf697
  have hBridge46 : q11EdgeS000G030082P04AtanPositive.hi = N3.frac (4536887109462122348505935630139045714387584700509257311104955202995382588193375053446950666395908820577149211823703357027723204742983749256747496970549807823674295896367655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3a2d607475e6b3a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4536887109459440250780338755391259990332888584897176506161204429352776067034887728874976369816347839059079215737563091371243084040811453847257603287293221306728390349017093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4536887109459440250780338755391259990332888584897176506161204429352776067034887728874976369816347839059079215737563091371243084040811453847257603287293221306728390349017093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P04AtanShifted.hi) = q11EdgeS000G030082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4536887109462122348505935630139045714387584700509257311104955202995382588193375053446950666395908820577149211823703357027723204742983749256747496970549807823674295896367655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4536887109462122348505935630139045714387584700509257311104955202995382588193375053446950666395908820577149211823703357027723204742983749256747496970549807823674295896367655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P04AtanShifted.lo) = q11EdgeS000G030082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082P04AtanValue_exact : atanI q11EdgeS000G030082P04AtanArgument = q11EdgeS000G030082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082P04AtanArgument q11EdgeS000G030082P04AtanMagnitude q11EdgeS000G030082P04AtanPositive q11EdgeS000G030082P04AtanValue
    q11EdgeS000G030082P04AtanMagnitude_exact q11EdgeS000G030082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P04AtanArgument = N3.frac (13247257542871157299) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (0 : Int) * 428641742000000000 ≤ (13247257542871157299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13247257542871157299 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P04AtanPositive.lo = N3.frac (4536887109459440250780338755391259990332888584897176506161204429352776067034887728874976369816347839059079215737563091371243084040811453847257603287293221306728390349017093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d717dca4b6bdf697
  have hBridge10 : q11EdgeS000G030082P04AtanPositive.hi = N3.frac (4536887109462122348505935630139045714387584700509257311104955202995382588193375053446950666395908820577149211823703357027723204742983749256747496970549807823674295896367655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3a2d607475e6b3a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1691544317647 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4536887109459440250780338755391259990332888584897176506161204429352776067034887728874976369816347839059079215737563091371243084040811453847257603287293221306728390349017093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 497390758693305424802169246674258614371913355744342900839760512275598160081909412772670099377610631571432957793699122172284685227935490768041366351227008960112748749737951232 rfl
  have hInt13 : (4536887109459440250780338755391259990332888584897176506161204429352776067034887728874976369816347839059079215737563091371243084040811453847257603287293221306728390349017093057 : Int) * 1099511627776 < ((1691544317647 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2451606839960328785892713351197725461860059463535854168005736681242208777099061893721667926798796423605800855936819745799919141194252659833702304154041829439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G030082P04AtanPositive.lo) = N3.frac (1691544317647) 1099511627776 := root129_rdn_cert (1691544317647 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1691544317649 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4536887109462122348505935630139045714387584700509257311104955202995382588193375053446950666395908820577149211823703357027723204742983749256747496970549807823674295896367655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 497390796164998349223557555835959471803192950611907078635876265198774740895639408504015953590596530972231749076707010030497483704312821664927293766524987065878453218101428223 rfl
  have hInt17 : (4536887109462122348505935630139045714387584700509257311104955202995382588193375053446950666395908820577149211823703357027723204742983749256747496970549807823674295896367655999 : Int) * 1099511627776 ≤ (1691544317649 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2451606802488635861471325042036024604428779868668289990209620928319032196285331897990322072585810524205002064653811857941706342717875328936816376738743851334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G030082P04AtanPositive.hi) = N3.frac (1691544317649) 1099511627776 := root129_rup_cert (1691544317649 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082P04AtanValue.lo = N3.frac (1691544317647) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G030082P04AtanValue.hi = N3.frac (1691544317649) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691544317647 : Int) * 1099511627776 = (1691544317647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082P04AtanPositive.lo) = q11EdgeS000G030082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691544317649 : Int) * 1099511627776 = (1691544317649 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082P04AtanPositive.hi) = q11EdgeS000G030082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082P04 : EV := ⟨⟨((-405696371773 : Rat) / 549755813888), ((-811392742287 : Rat) / 1099511627776)⟩, ⟨((554511128567 : Rat) / 1099511627776), ((1109022258653 : Rat) / 2199023255552)⟩, ⟨((1691544317647 : Rat) / 1099511627776), ((1691544317649 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G030082P04AtU_exact : edge q11EdgeS000G030082P04U q11EdgeS000G030082Y = q11EdgeS000G030082P04 := by
  refine q11Edge082_exact q11EdgeS000G030082P04U q11EdgeS000G030082Y q11EdgeS000G030082P04LogArgument q11EdgeS000G030082P04AtanArgument q11EdgeS000G030082P04LogValue q11EdgeS000G030082P04AtanValue q11EdgeS000G030082P04
    q11EdgeS000G030082P04LogArgument_exact q11EdgeS000G030082P04AtanArgument_exact q11EdgeS000G030082P04LogValue_exact q11EdgeS000G030082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P04U = N3.frac (13247257542871157299) (8004379534691005000) := rfl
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
  have hInt18 : (0 : Int) * 8004379534691005000 ≤ (13247257542871157299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13247257542871157299 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082P04LogValue.lo = N3.frac (554511128567) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G030082P04LogValue.hi = N3.frac (1109022258653) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554511128567 : Int) * (1099511627776 : Int) = (554511128567 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.lo) = N3.frac (554511128567) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109022258653 : Int) * (2199023255552 : Int) = (1109022258653 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.hi) = N3.frac (1109022258653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082P04AtanValue.lo = N3.frac (1691544317647) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G030082P04AtanValue.hi = N3.frac (1691544317649) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554511128567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545000499209 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.lo) - (1 : Rat)) = N3.frac (-545000499209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13247257542871157299 : Int) * (-545000499209 : Int) * (8800908371525008368735354880000 : Int) = (-7219761974014971447122564076491 : Int) * 8004379534691005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.lo) - (1 : Rat))) = N3.frac (-7219761974014971447122564076491) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (1691544317647 : Int) * (13751419330507825576148992 : Int) = (1132916410916267845428125 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082P04AtanValue.lo) = N3.frac (1132916410916267845428125) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7219761974014971447122564076491 : Int) * 13751419330507825576148992 + (1132916410916267845428125 : Int) * 8800908371525008368735354880000) * (8800908371525008368735354880000 : Int) = (-6494695471028560026048564076491 : Int) * 8800908371525008368735354880000 * 13751419330507825576148992 := rfl
  have hBridge57 : ((q11EdgeS000G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P04AtanValue.lo)) = N3.frac (-6494695471028560026048564076491) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109022258653 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090000996899 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1090000996899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (13247257542871157299 : Int) * (-1090000996899 : Int) * (17601816743050016737470709760000 : Int) = (-14439523927907358686623840215801 : Int) * 8004379534691005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.hi) - (1 : Rat))) = N3.frac (-14439523927907358686623840215801) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (1691544317649 : Int) * (13751419330507825576148992 : Int) = (1132916410917607350871875 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082P04AtanValue.hi) = N3.frac (1132916410917607350871875) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17601816743050016737470709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-14439523927907358686623840215801 : Int) * 13751419330507825576148992 + (1132916410917607350871875 : Int) * 17601816743050016737470709760000) * (17601816743050016737470709760000 : Int) = (-12989390921932821277507840215801 : Int) * 17601816743050016737470709760000 * 13751419330507825576148992 := rfl
  have hBridge77 : ((q11EdgeS000G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P04AtanValue.hi)) = N3.frac (-12989390921932821277507840215801) (17601816743050016737470709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8800908371525008368735354880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-811392743546 : Int) * 8800908371525008368735354880000 ≤ (-6494695471028560026048564076491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8608521032807957521082020265984 rfl
  have hInt80 : (-6494695471028560026048564076491 : Int) * 1099511627776 < ((-811392743546 : Int)+1) * 8800908371525008368735354880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192387338717050847653334614015 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P04AtanValue.lo))) = N3.frac (-811392743546) 1099511627776 := root129_rdn_cert (-811392743546 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17601816743050016737470709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-811392742287 : Int)-1) * 17601816743050016737470709760000 < (-12989390921932821277507840215801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032082807924944966653705191423 rfl
  have hInt84 : (-12989390921932821277507840215801 : Int) * 1099511627776 ≤ (-811392742287 : Int) * 17601816743050016737470709760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16569733935125071770817004568576 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P04AtanValue.hi))) = N3.frac (-811392742287) 1099511627776 := root129_rup_cert (-811392742287 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082P04.g.lo = N3.frac (-405696371773) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-811392743546 : Int) * 549755813888 = (-405696371773 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P04AtanValue.lo))) = q11EdgeS000G030082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082P04.g.hi = N3.frac (-811392742287) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-811392742287 : Int) * 1099511627776 = (-811392742287 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P04AtanValue.hi))) = q11EdgeS000G030082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082P04.l.lo = N3.frac (554511128567) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554511128567 : Int) * 1099511627776 = (554511128567 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.lo) = q11EdgeS000G030082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082P04.l.hi = N3.frac (1109022258653) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109022258653 : Int) * 2199023255552 = (1109022258653 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P04LogValue.hi) = q11EdgeS000G030082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082P04.a.lo = N3.frac (1691544317647) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691544317647 : Int) * 1099511627776 = (1691544317647 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G030082P04AtanValue.lo = q11EdgeS000G030082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082P04.a.hi = N3.frac (1691544317649) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691544317649 : Int) * 1099511627776 = (1691544317649 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G030082P04AtanValue.hi = q11EdgeS000G030082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082P04_exact : edge (q11EdgeS000G030082X - pinnedEdge 4) q11EdgeS000G030082Y = q11EdgeS000G030082P04 := by
  rw [q11EdgeS000G030082P04U_exact]
  exact q11EdgeS000G030082P04AtU_exact

end Li2Lean.P0.Q11Data
end
