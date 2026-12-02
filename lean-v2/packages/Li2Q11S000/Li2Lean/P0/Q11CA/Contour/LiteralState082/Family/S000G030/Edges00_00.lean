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
def q11EdgeS000G030082P00U : Rat := ((17249447310216659799 : Rat) / 8004379534691005000)
def q11EdgeS000G030082P00LogArgument : Rat := ((297727166250925554238138322848502720401 : Rat) / 64070091735380189716260827910025000000)
def q11EdgeS000G030082P00AtanArgument : Rat := ((17249447310216659799 : Rat) / 428641742000000000)
theorem q11EdgeS000G030082P00U_exact : q11EdgeS000G030082X - pinnedEdge 0 = q11EdgeS000G030082P00U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 32 - (8 : Int) * 8004379534691005000) * (8004379534691005000 : Int) = (17249447310216659799 : Int) * 8004379534691005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G030082X - pinnedEdge 0) = N3.frac (17249447310216659799) (8004379534691005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082P00U = N3.frac (17249447310216659799) (8004379534691005000) := rfl
  have hInt9 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17249447310216659799 : Int) * 8004379534691005000 = (17249447310216659799 : Int) * 8004379534691005000 := rfl
  have hBridge12 : (q11EdgeS000G030082X - pinnedEdge 0) = q11EdgeS000G030082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082P00LogArgument_exact : q11EdgeS000G030082P00U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082P00LogArgument := by
  have hBridge1 : q11EdgeS000G030082P00U = N3.frac (17249447310216659799) (8004379534691005000) := rfl
  have hInt2 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17249447310216659799 : Int) * (17249447310216659799 : Int) * (64070091735380189716260827910025000000 : Int) = (297543432507940759674138322848502720401 : Int) * 8004379534691005000 * 8004379534691005000 := rfl
  have hBridge6 : (q11EdgeS000G030082P00U * q11EdgeS000G030082P00U) = N3.frac (297543432507940759674138322848502720401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00U ^ 2) = (q11EdgeS000G030082P00U * q11EdgeS000G030082P00U) := pow_two q11EdgeS000G030082P00U
  have hBridge8 : (q11EdgeS000G030082P00U ^ 2) = N3.frac (297543432507940759674138322848502720401) (64070091735380189716260827910025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((297543432507940759674138322848502720401 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 64070091735380189716260827910025000000) * (64070091735380189716260827910025000000 : Int) = (297727166250925554238138322848502720401 : Int) * 64070091735380189716260827910025000000 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082P00U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (297727166250925554238138322848502720401) (64070091735380189716260827910025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082P00LogArgument = N3.frac (297727166250925554238138322848502720401) (64070091735380189716260827910025000000) := rfl
  have hInt23 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297727166250925554238138322848502720401 : Int) * 64070091735380189716260827910025000000 = (297727166250925554238138322848502720401 : Int) * 64070091735380189716260827910025000000 := rfl
  have hBridge26 : ((q11EdgeS000G030082P00U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082P00AtanArgument_exact : q11EdgeS000G030082P00U / q11EdgeS000G030082Y = q11EdgeS000G030082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G030082P00U = N3.frac (17249447310216659799) (8004379534691005000) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17249447310216659799 : Int) * 1600875906938201 * (428641742000000000 : Int) = (17249447310216659799 : Int) * 8004379534691005000 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082P00U / q11EdgeS000G030082Y) = N3.frac (17249447310216659799) (428641742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082P00AtanArgument = N3.frac (17249447310216659799) (428641742000000000) := rfl
  have hInt10 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17249447310216659799 : Int) * 428641742000000000 = (17249447310216659799 : Int) * 428641742000000000 := rfl
  have hBridge13 : (q11EdgeS000G030082P00U / q11EdgeS000G030082Y) = q11EdgeS000G030082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082P00LogK : Int := 2
def q11EdgeS000G030082P00LogDown : Rat := ((638664766061 : Rat) / 549755813888)
def q11EdgeS000G030082P00LogUp : Rat := ((1277329532123 : Rat) / 1099511627776)
def q11EdgeS000G030082P00LogY : Rat := ((88908952173 : Rat) / 1188420579949)
theorem q11EdgeS000G030082P00LogK_exact : logRed q11EdgeS000G030082P00LogArgument = q11EdgeS000G030082P00LogK := by
  have hBridge1 : q11EdgeS000G030082P00LogArgument = N3.frac (297727166250925554238138322848502720401) (64070091735380189716260827910025000000) := rfl
  have hInt2 : (64070091735380189716260827910025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22364615020940452249911885980215560399 : Int) * 297727166250925554238138322848502720401 + (103926079612596535575362287525811078089 : Int) * 64070091735380189716260827910025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082P00LogArgument.num = (297727166250925554238138322848502720401 : Int) ∧ q11EdgeS000G030082P00LogArgument.den = (64070091735380189716260827910025000000 : Nat) := N3.canonical hInt2 (-22364615020940452249911885980215560399) (103926079612596535575362287525811078089) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 297727166250925554238138322848502720401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (297727166250925554238138322848502720401 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 297727166250925554238138322848502720401 = 127 := N3.log2 hInt5 hInt6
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
  have hInt21 : (297727166250925554238138322848502720401 : Int) * 1 * (256280366941520758865043311640100000000 : Int) = (297727166250925554238138322848502720401 : Int) * 64070091735380189716260827910025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082P00LogArgument / pow2z (2 : Int)) = N3.frac (297727166250925554238138322848502720401) (256280366941520758865043311640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (297727166250925554238138322848502720401 : Int) * 3 ≤ (4 : Int) * 256280366941520758865043311640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131939969013306372745758278014891838797 rfl
  have hBridge42 : (q11EdgeS000G030082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (256280366941520758865043311640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256280366941520758865043311640099999999 rfl
  have hInt45 : (2 : Int) * 256280366941520758865043311640100000000 ≤ (297727166250925554238138322848502720401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380620764869735144984328345265308161203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G030082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 297727166250925554238138322848502720401 : Int) - (Nat.log2 64070091735380189716260827910025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G030082P00LogDown_exact : rdn (q11EdgeS000G030082P00LogArgument / pow2z q11EdgeS000G030082P00LogK) = q11EdgeS000G030082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G030082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P00LogArgument = N3.frac (297727166250925554238138322848502720401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (256280366941520758865043311640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (297727166250925554238138322848502720401 : Int) * 1 * (256280366941520758865043311640100000000 : Int) = (297727166250925554238138322848502720401 : Int) * 64070091735380189716260827910025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P00LogArgument / pow2z q11EdgeS000G030082P00LogK) = N3.frac (297727166250925554238138322848502720401) (256280366941520758865043311640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (256280366941520758865043311640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277329532122 : Int) * 256280366941520758865043311640100000000 ≤ (297727166250925554238138322848502720401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223740350734285896489469699175513458176 rfl
  have hInt18 : (297727166250925554238138322848502720401 : Int) * 1099511627776 < ((1277329532122 : Int)+1) * 256280366941520758865043311640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32540016207234862375573612464586541823 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082P00LogArgument / pow2z q11EdgeS000G030082P00LogK)) = N3.frac (1277329532122) 1099511627776 := root129_rdn_cert (1277329532122 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P00LogDown = N3.frac (638664766061) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277329532122 : Int) * 549755813888 = (638664766061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082P00LogArgument / pow2z q11EdgeS000G030082P00LogK)) = q11EdgeS000G030082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P00LogUp_exact : rup (q11EdgeS000G030082P00LogArgument / pow2z q11EdgeS000G030082P00LogK) = q11EdgeS000G030082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G030082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P00LogArgument = N3.frac (297727166250925554238138322848502720401) (64070091735380189716260827910025000000) := rfl
  have hInt10 : (64070091735380189716260827910025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (256280366941520758865043311640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (297727166250925554238138322848502720401 : Int) * 1 * (256280366941520758865043311640100000000 : Int) = (297727166250925554238138322848502720401 : Int) * 64070091735380189716260827910025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P00LogArgument / pow2z q11EdgeS000G030082P00LogK) = N3.frac (297727166250925554238138322848502720401) (256280366941520758865043311640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (256280366941520758865043311640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277329532123 : Int)-1) * 256280366941520758865043311640100000000 < (297727166250925554238138322848502720401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223740350734285896489469699175513458175 rfl
  have hInt18 : (297727166250925554238138322848502720401 : Int) * 1099511627776 ≤ (1277329532123 : Int) * 256280366941520758865043311640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32540016207234862375573612464586541824 rfl
  have hBridge19 : (rup (q11EdgeS000G030082P00LogArgument / pow2z q11EdgeS000G030082P00LogK)) = N3.frac (1277329532123) 1099511627776 := root129_rup_cert (1277329532123 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P00LogUp = N3.frac (1277329532123) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277329532123 : Int) * 1099511627776 = (1277329532123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082P00LogArgument / pow2z q11EdgeS000G030082P00LogK)) = q11EdgeS000G030082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P00LogY_exact : logCoordinate q11EdgeS000G030082P00LogDown = q11EdgeS000G030082P00LogY := by
  have hBridge1 : q11EdgeS000G030082P00LogDown = N3.frac (638664766061) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638664766061 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88908952173 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082P00LogDown - (1 : Rat)) = N3.frac (88908952173) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638664766061 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188420579949 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082P00LogDown + (1 : Rat)) = N3.frac (1188420579949) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88908952173 : Int) * 549755813888 * (1188420579949 : Int) = (88908952173 : Int) * 549755813888 * (1188420579949 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082P00LogDown - (1 : Rat)) / (q11EdgeS000G030082P00LogDown + (1 : Rat))) = N3.frac (88908952173) (1188420579949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082P00LogDown = ((q11EdgeS000G030082P00LogDown - (1 : Rat)) / (q11EdgeS000G030082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082P00LogDown = N3.frac (88908952173) (1188420579949) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt23 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88908952173 : Int) * 1188420579949 = (88908952173 : Int) * 1188420579949 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082P00LogDown = q11EdgeS000G030082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082P00LogH0 : Rat := ((2167577231317212329690722868650813759682944027850087980244082277930586748578551993125175243062256707550243302957142231377772 : Rat) / 2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385)
def q11EdgeS000G030082P00LogH1 : Rat := ((1537035385332349949148915314266607146878235769202646128262705803976266406969091397899045100569846209 : Rat) / 4595611371811224798637218852744040012564407307873259194794996077772870152232463054782403932099613155)
def q11EdgeS000G030082P00LogH2 : Rat := ((217797072714960541277721044940924135467808810225191224034968962089860710752 : Rat) / 1084630250751926300229254547282963088695413108845693909691951243853081003385)
def q11EdgeS000G030082P00LogH3 : Rat := ((22037809149487732861748577024304797443686520730535 : Rat) / 153592985002454741991195206666424473714563186280477)
def q11EdgeS000G030082P00LogH4 : Rat := ((15606921439297999722065972 : Rat) / 139822004009785432583417499)
def q11EdgeS000G030082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P00LogP1 : Rat := ((7904801776500801421929 : Rat) / 1412343474846317500842601)
def q11EdgeS000G030082P00LogP2 : Rat := ((62485891125770226115226171156014108282081041 : Rat) / 1994714090940970675210327359304213944344976445201)
def q11EdgeS000G030082P00LogP3 : Rat := ((493938583177224145889847830209577412541616713000379976764012548089 : Rat) / 2817221430524483896699362460475228801806267815183620544654418815202807801)
def q11EdgeS000G030082P00LogP4 : Rat := ((3904486589781610295980901719479202317242848197111728216758106515300930070222569691643681 : Rat) / 3978884304598463029123133205838995681873945721102388913242420846556597534400400913231518555930401)
def q11EdgeS000G030082P00LogP5 : Rat := ((30864192531229228955875060132023234407347367449645077410178240906383014463047518588292398651060910514007680649 : Rat) / 5619551284768066870421950754288291079743672720196679725789624830225402404847537014335522422545333765901491915063011813001)
def q11EdgeS000G030082P00LogP6 : Rat := ((243975323951123576019841820565072587929049391923744237705451544266724842286984238724514335399918181691778412361660505365446537551921 : Rat) / 7936736588606419447217783739873632641665176672556642696645237997418608381394675538507529238719415647081451871285463693185574194647482634146455601)
theorem q11EdgeS000G030082P00LogH6_exact : hsum (q11EdgeS000G030082P00LogY ^ 2) 6 0 = q11EdgeS000G030082P00LogH6 := by
  have hBridge1 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt2 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge6 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge8 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082P00LogH5_exact : hsum (q11EdgeS000G030082P00LogY ^ 2) 5 1 = q11EdgeS000G030082P00LogH5 := by
  have hBridge1 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt2 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge6 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge8 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7904801776500801421929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1412343474846317500842601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH6)) = q11EdgeS000G030082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P00LogY ^ 2) 5 0 q11EdgeS000G030082P00LogH6 q11EdgeS000G030082P00LogH5 q11EdgeS000G030082P00LogH6_exact hBridge32
theorem q11EdgeS000G030082P00LogH4_exact : hsum (q11EdgeS000G030082P00LogY ^ 2) 4 2 = q11EdgeS000G030082P00LogH4 := by
  have hBridge1 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt2 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge6 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge8 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P00LogH4 = N3.frac (15606921439297999722065972) (139822004009785432583417499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15535778223309492509268611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7904801776500801421929 : Int) * (1 : Int) * (15535778223309492509268611 : Int) = (7904801776500801421929 : Int) * 1412343474846317500842601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH5) = N3.frac (7904801776500801421929) (15535778223309492509268611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15535778223309492509268611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139822004009785432583417499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15535778223309492509268611 + (7904801776500801421929 : Int) * 9) * (139822004009785432583417499 : Int) = (15606921439297999722065972 : Int) * 9 * 15535778223309492509268611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH5)) = N3.frac (15606921439297999722065972) (139822004009785432583417499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139822004009785432583417499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139822004009785432583417499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15606921439297999722065972 : Int) * 139822004009785432583417499 = (15606921439297999722065972 : Int) * 139822004009785432583417499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH5)) = q11EdgeS000G030082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P00LogY ^ 2) 4 1 q11EdgeS000G030082P00LogH5 q11EdgeS000G030082P00LogH4 q11EdgeS000G030082P00LogH5_exact hBridge32
theorem q11EdgeS000G030082P00LogH3_exact : hsum (q11EdgeS000G030082P00LogY ^ 2) 3 3 = q11EdgeS000G030082P00LogH3 := by
  have hBridge1 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt2 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge6 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge8 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P00LogH3 = N3.frac (22037809149487732861748577024304797443686520730535) (153592985002454741991195206666424473714563186280477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P00LogH4 = N3.frac (15606921439297999722065972) (139822004009785432583417499) := rfl
  have hInt19 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139822004009785432583417499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21941855000350677427313600952346353387794740897211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7904801776500801421929 : Int) * (15606921439297999722065972 : Int) * (21941855000350677427313600952346353387794740897211 : Int) = (13707735591007919204996581708349150841682833332 : Int) * 1412343474846317500842601 * 139822004009785432583417499 := rfl
  have hBridge23 : ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH4) = N3.frac (13707735591007919204996581708349150841682833332) (21941855000350677427313600952346353387794740897211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21941855000350677427313600952346353387794740897211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153592985002454741991195206666424473714563186280477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21941855000350677427313600952346353387794740897211 + (13707735591007919204996581708349150841682833332 : Int) * 7) * (153592985002454741991195206666424473714563186280477 : Int) = (22037809149487732861748577024304797443686520730535 : Int) * 7 * 21941855000350677427313600952346353387794740897211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH4)) = N3.frac (22037809149487732861748577024304797443686520730535) (153592985002454741991195206666424473714563186280477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153592985002454741991195206666424473714563186280477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153592985002454741991195206666424473714563186280477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22037809149487732861748577024304797443686520730535 : Int) * 153592985002454741991195206666424473714563186280477 = (22037809149487732861748577024304797443686520730535 : Int) * 153592985002454741991195206666424473714563186280477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH4)) = q11EdgeS000G030082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P00LogY ^ 2) 3 2 q11EdgeS000G030082P00LogH4 q11EdgeS000G030082P00LogH3 q11EdgeS000G030082P00LogH4_exact hBridge32
theorem q11EdgeS000G030082P00LogH2_exact : hsum (q11EdgeS000G030082P00LogY ^ 2) 2 4 = q11EdgeS000G030082P00LogH2 := by
  have hBridge1 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt2 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge6 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge8 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P00LogH2 = N3.frac (217797072714960541277721044940924135467808810225191224034968962089860710752) (1084630250751926300229254547282963088695413108845693909691951243853081003385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P00LogH3 = N3.frac (22037809149487732861748577024304797443686520730535) (153592985002454741991195206666424473714563186280477) := rfl
  have hInt19 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153592985002454741991195206666424473714563186280477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216926050150385260045850909456592617739082621769138781938390248770616200677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7904801776500801421929 : Int) * (22037809149487732861748577024304797443686520730535 : Int) * (216926050150385260045850909456592617739082621769138781938390248770616200677 : Int) = (174204512915056246374027096866303545745237691210488419315742663848902015 : Int) * 1412343474846317500842601 * 153592985002454741991195206666424473714563186280477 := rfl
  have hBridge23 : ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH3) = N3.frac (174204512915056246374027096866303545745237691210488419315742663848902015) (216926050150385260045850909456592617739082621769138781938390248770616200677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216926050150385260045850909456592617739082621769138781938390248770616200677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1084630250751926300229254547282963088695413108845693909691951243853081003385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216926050150385260045850909456592617739082621769138781938390248770616200677 + (174204512915056246374027096866303545745237691210488419315742663848902015 : Int) * 5) * (1084630250751926300229254547282963088695413108845693909691951243853081003385 : Int) = (217797072714960541277721044940924135467808810225191224034968962089860710752 : Int) * 5 * 216926050150385260045850909456592617739082621769138781938390248770616200677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH3)) = N3.frac (217797072714960541277721044940924135467808810225191224034968962089860710752) (1084630250751926300229254547282963088695413108845693909691951243853081003385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1084630250751926300229254547282963088695413108845693909691951243853081003385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1084630250751926300229254547282963088695413108845693909691951243853081003385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217797072714960541277721044940924135467808810225191224034968962089860710752 : Int) * 1084630250751926300229254547282963088695413108845693909691951243853081003385 = (217797072714960541277721044940924135467808810225191224034968962089860710752 : Int) * 1084630250751926300229254547282963088695413108845693909691951243853081003385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH3)) = q11EdgeS000G030082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P00LogY ^ 2) 2 3 q11EdgeS000G030082P00LogH3 q11EdgeS000G030082P00LogH2 q11EdgeS000G030082P00LogH3_exact hBridge32
theorem q11EdgeS000G030082P00LogH1_exact : hsum (q11EdgeS000G030082P00LogY ^ 2) 1 5 = q11EdgeS000G030082P00LogH1 := by
  have hBridge1 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt2 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge6 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge8 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P00LogH1 = N3.frac (1537035385332349949148915314266607146878235769202646128262705803976266406969091397899045100569846209) (4595611371811224798637218852744040012564407307873259194794996077772870152232463054782403932099613155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P00LogH2 = N3.frac (217797072714960541277721044940924135467808810225191224034968962089860710752) (1084630250751926300229254547282963088695413108845693909691951243853081003385) := rfl
  have hInt19 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1084630250751926300229254547282963088695413108845693909691951243853081003385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1531870457270408266212406284248013337521469102624419731598332025924290050744154351594134644033204385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7904801776500801421929 : Int) * (217797072714960541277721044940924135467808810225191224034968962089860710752 : Int) * (1531870457270408266212406284248013337521469102624419731598332025924290050744154351594134644033204385 : Int) = (1721642687313894312169676672864603118922222192742132221457926017325452074979015434970152178880608 : Int) * 1412343474846317500842601 * 1084630250751926300229254547282963088695413108845693909691951243853081003385 := rfl
  have hBridge23 : ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH2) = N3.frac (1721642687313894312169676672864603118922222192742132221457926017325452074979015434970152178880608) (1531870457270408266212406284248013337521469102624419731598332025924290050744154351594134644033204385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1531870457270408266212406284248013337521469102624419731598332025924290050744154351594134644033204385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4595611371811224798637218852744040012564407307873259194794996077772870152232463054782403932099613155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1531870457270408266212406284248013337521469102624419731598332025924290050744154351594134644033204385 + (1721642687313894312169676672864603118922222192742132221457926017325452074979015434970152178880608 : Int) * 3) * (4595611371811224798637218852744040012564407307873259194794996077772870152232463054782403932099613155 : Int) = (1537035385332349949148915314266607146878235769202646128262705803976266406969091397899045100569846209 : Int) * 3 * 1531870457270408266212406284248013337521469102624419731598332025924290050744154351594134644033204385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH2)) = N3.frac (1537035385332349949148915314266607146878235769202646128262705803976266406969091397899045100569846209) (4595611371811224798637218852744040012564407307873259194794996077772870152232463054782403932099613155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4595611371811224798637218852744040012564407307873259194794996077772870152232463054782403932099613155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4595611371811224798637218852744040012564407307873259194794996077772870152232463054782403932099613155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1537035385332349949148915314266607146878235769202646128262705803976266406969091397899045100569846209 : Int) * 4595611371811224798637218852744040012564407307873259194794996077772870152232463054782403932099613155 = (1537035385332349949148915314266607146878235769202646128262705803976266406969091397899045100569846209 : Int) * 4595611371811224798637218852744040012564407307873259194794996077772870152232463054782403932099613155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH2)) = q11EdgeS000G030082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P00LogY ^ 2) 1 4 q11EdgeS000G030082P00LogH2 q11EdgeS000G030082P00LogH1 q11EdgeS000G030082P00LogH2_exact hBridge32
theorem q11EdgeS000G030082P00LogH0_exact : hsum (q11EdgeS000G030082P00LogY ^ 2) 0 6 = q11EdgeS000G030082P00LogH0 := by
  have hBridge1 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt2 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge6 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge8 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P00LogH0 = N3.frac (2167577231317212329690722868650813759682944027850087980244082277930586748578551993125175243062256707550243302957142231377772) (2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P00LogH1 = N3.frac (1537035385332349949148915314266607146878235769202646128262705803976266406969091397899045100569846209) (4595611371811224798637218852744040012564407307873259194794996077772870152232463054782403932099613155) := rfl
  have hInt19 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4595611371811224798637218852744040012564407307873259194794996077772870152232463054782403932099613155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7904801776500801421929 : Int) * (1537035385332349949148915314266607146878235769202646128262705803976266406969091397899045100569846209 : Int) * (2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 : Int) = (4049986681506584578271828249821693981630030574366285815076718293806822712250242605999110382303207678168915657882683372387 : Int) * 1412343474846317500842601 * 4595611371811224798637218852744040012564407307873259194794996077772870152232463054782403932099613155 := rfl
  have hBridge23 : ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH1) = N3.frac (4049986681506584578271828249821693981630030574366285815076718293806822712250242605999110382303207678168915657882683372387) (2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 + (4049986681506584578271828249821693981630030574366285815076718293806822712250242605999110382303207678168915657882683372387 : Int) * 1) * (2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 : Int) = (2167577231317212329690722868650813759682944027850087980244082277930586748578551993125175243062256707550243302957142231377772 : Int) * 1 * 2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH1)) = N3.frac (2167577231317212329690722868650813759682944027850087980244082277930586748578551993125175243062256707550243302957142231377772) (2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2167577231317212329690722868650813759682944027850087980244082277930586748578551993125175243062256707550243302957142231377772 : Int) * 2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 = (2167577231317212329690722868650813759682944027850087980244082277930586748578551993125175243062256707550243302957142231377772 : Int) * 2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P00LogY ^ 2) * q11EdgeS000G030082P00LogH1)) = q11EdgeS000G030082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P00LogY ^ 2) 0 5 q11EdgeS000G030082P00LogH1 q11EdgeS000G030082P00LogH0 q11EdgeS000G030082P00LogH1_exact hBridge32
theorem q11EdgeS000G030082P00LogP0_exact : (q11EdgeS000G030082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P00LogP0 := by
  have hBridge1 : q11EdgeS000G030082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082P00LogP1_exact : (q11EdgeS000G030082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P00LogP1 := by
  have hBridge1 : q11EdgeS000G030082P00LogP1 = N3.frac (7904801776500801421929) (1412343474846317500842601) := rfl
  have hBridge2 : q11EdgeS000G030082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt4 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge8 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge10 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7904801776500801421929 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1 * 1412343474846317500842601 := rfl
  have hBridge15 : (q11EdgeS000G030082P00LogP0 * (q11EdgeS000G030082P00LogY ^ 2)) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7904801776500801421929 : Int) * 1412343474846317500842601 = (7904801776500801421929 : Int) * 1412343474846317500842601 := rfl
  have hBridge19 : (q11EdgeS000G030082P00LogP0 * (q11EdgeS000G030082P00LogY ^ 2)) = q11EdgeS000G030082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P00LogY ^ 2) 0 q11EdgeS000G030082P00LogP0 q11EdgeS000G030082P00LogP1 q11EdgeS000G030082P00LogP0_exact hBridge19
theorem q11EdgeS000G030082P00LogP2_exact : (q11EdgeS000G030082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P00LogP2 := by
  have hBridge1 : q11EdgeS000G030082P00LogP2 = N3.frac (62485891125770226115226171156014108282081041) (1994714090940970675210327359304213944344976445201) := rfl
  have hBridge2 : q11EdgeS000G030082P00LogP1 = N3.frac (7904801776500801421929) (1412343474846317500842601) := rfl
  have hBridge3 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt4 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge8 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge10 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge9.trans hBridge8
  have hInt11 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1994714090940970675210327359304213944344976445201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7904801776500801421929 : Int) * (7904801776500801421929 : Int) * (1994714090940970675210327359304213944344976445201 : Int) = (62485891125770226115226171156014108282081041 : Int) * 1412343474846317500842601 * 1412343474846317500842601 := rfl
  have hBridge15 : (q11EdgeS000G030082P00LogP1 * (q11EdgeS000G030082P00LogY ^ 2)) = N3.frac (62485891125770226115226171156014108282081041) (1994714090940970675210327359304213944344976445201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1994714090940970675210327359304213944344976445201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1994714090940970675210327359304213944344976445201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62485891125770226115226171156014108282081041 : Int) * 1994714090940970675210327359304213944344976445201 = (62485891125770226115226171156014108282081041 : Int) * 1994714090940970675210327359304213944344976445201 := rfl
  have hBridge19 : (q11EdgeS000G030082P00LogP1 * (q11EdgeS000G030082P00LogY ^ 2)) = q11EdgeS000G030082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P00LogY ^ 2) 1 q11EdgeS000G030082P00LogP1 q11EdgeS000G030082P00LogP2 q11EdgeS000G030082P00LogP1_exact hBridge19
theorem q11EdgeS000G030082P00LogP3_exact : (q11EdgeS000G030082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P00LogP3 := by
  have hBridge1 : q11EdgeS000G030082P00LogP3 = N3.frac (493938583177224145889847830209577412541616713000379976764012548089) (2817221430524483896699362460475228801806267815183620544654418815202807801) := rfl
  have hBridge2 : q11EdgeS000G030082P00LogP2 = N3.frac (62485891125770226115226171156014108282081041) (1994714090940970675210327359304213944344976445201) := rfl
  have hBridge3 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt4 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge8 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge10 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge9.trans hBridge8
  have hInt11 : (1994714090940970675210327359304213944344976445201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2817221430524483896699362460475228801806267815183620544654418815202807801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62485891125770226115226171156014108282081041 : Int) * (7904801776500801421929 : Int) * (2817221430524483896699362460475228801806267815183620544654418815202807801 : Int) = (493938583177224145889847830209577412541616713000379976764012548089 : Int) * 1994714090940970675210327359304213944344976445201 * 1412343474846317500842601 := rfl
  have hBridge15 : (q11EdgeS000G030082P00LogP2 * (q11EdgeS000G030082P00LogY ^ 2)) = N3.frac (493938583177224145889847830209577412541616713000379976764012548089) (2817221430524483896699362460475228801806267815183620544654418815202807801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2817221430524483896699362460475228801806267815183620544654418815202807801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2817221430524483896699362460475228801806267815183620544654418815202807801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (493938583177224145889847830209577412541616713000379976764012548089 : Int) * 2817221430524483896699362460475228801806267815183620544654418815202807801 = (493938583177224145889847830209577412541616713000379976764012548089 : Int) * 2817221430524483896699362460475228801806267815183620544654418815202807801 := rfl
  have hBridge19 : (q11EdgeS000G030082P00LogP2 * (q11EdgeS000G030082P00LogY ^ 2)) = q11EdgeS000G030082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P00LogY ^ 2) 2 q11EdgeS000G030082P00LogP2 q11EdgeS000G030082P00LogP3 q11EdgeS000G030082P00LogP2_exact hBridge19
theorem q11EdgeS000G030082P00LogP4_exact : (q11EdgeS000G030082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P00LogP4 := by
  have hBridge1 : q11EdgeS000G030082P00LogP4 = N3.frac (3904486589781610295980901719479202317242848197111728216758106515300930070222569691643681) (3978884304598463029123133205838995681873945721102388913242420846556597534400400913231518555930401) := rfl
  have hBridge2 : q11EdgeS000G030082P00LogP3 = N3.frac (493938583177224145889847830209577412541616713000379976764012548089) (2817221430524483896699362460475228801806267815183620544654418815202807801) := rfl
  have hBridge3 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt4 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge8 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge10 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge9.trans hBridge8
  have hInt11 : (2817221430524483896699362460475228801806267815183620544654418815202807801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3978884304598463029123133205838995681873945721102388913242420846556597534400400913231518555930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (493938583177224145889847830209577412541616713000379976764012548089 : Int) * (7904801776500801421929 : Int) * (3978884304598463029123133205838995681873945721102388913242420846556597534400400913231518555930401 : Int) = (3904486589781610295980901719479202317242848197111728216758106515300930070222569691643681 : Int) * 2817221430524483896699362460475228801806267815183620544654418815202807801 * 1412343474846317500842601 := rfl
  have hBridge15 : (q11EdgeS000G030082P00LogP3 * (q11EdgeS000G030082P00LogY ^ 2)) = N3.frac (3904486589781610295980901719479202317242848197111728216758106515300930070222569691643681) (3978884304598463029123133205838995681873945721102388913242420846556597534400400913231518555930401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3978884304598463029123133205838995681873945721102388913242420846556597534400400913231518555930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3978884304598463029123133205838995681873945721102388913242420846556597534400400913231518555930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3904486589781610295980901719479202317242848197111728216758106515300930070222569691643681 : Int) * 3978884304598463029123133205838995681873945721102388913242420846556597534400400913231518555930401 = (3904486589781610295980901719479202317242848197111728216758106515300930070222569691643681 : Int) * 3978884304598463029123133205838995681873945721102388913242420846556597534400400913231518555930401 := rfl
  have hBridge19 : (q11EdgeS000G030082P00LogP3 * (q11EdgeS000G030082P00LogY ^ 2)) = q11EdgeS000G030082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P00LogY ^ 2) 3 q11EdgeS000G030082P00LogP3 q11EdgeS000G030082P00LogP4 q11EdgeS000G030082P00LogP3_exact hBridge19
theorem q11EdgeS000G030082P00LogP5_exact : (q11EdgeS000G030082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P00LogP5 := by
  have hBridge1 : q11EdgeS000G030082P00LogP5 = N3.frac (30864192531229228955875060132023234407347367449645077410178240906383014463047518588292398651060910514007680649) (5619551284768066870421950754288291079743672720196679725789624830225402404847537014335522422545333765901491915063011813001) := rfl
  have hBridge2 : q11EdgeS000G030082P00LogP4 = N3.frac (3904486589781610295980901719479202317242848197111728216758106515300930070222569691643681) (3978884304598463029123133205838995681873945721102388913242420846556597534400400913231518555930401) := rfl
  have hBridge3 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt4 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge8 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge10 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge9.trans hBridge8
  have hInt11 : (3978884304598463029123133205838995681873945721102388913242420846556597534400400913231518555930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5619551284768066870421950754288291079743672720196679725789624830225402404847537014335522422545333765901491915063011813001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3904486589781610295980901719479202317242848197111728216758106515300930070222569691643681 : Int) * (7904801776500801421929 : Int) * (5619551284768066870421950754288291079743672720196679725789624830225402404847537014335522422545333765901491915063011813001 : Int) = (30864192531229228955875060132023234407347367449645077410178240906383014463047518588292398651060910514007680649 : Int) * 3978884304598463029123133205838995681873945721102388913242420846556597534400400913231518555930401 * 1412343474846317500842601 := rfl
  have hBridge15 : (q11EdgeS000G030082P00LogP4 * (q11EdgeS000G030082P00LogY ^ 2)) = N3.frac (30864192531229228955875060132023234407347367449645077410178240906383014463047518588292398651060910514007680649) (5619551284768066870421950754288291079743672720196679725789624830225402404847537014335522422545333765901491915063011813001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5619551284768066870421950754288291079743672720196679725789624830225402404847537014335522422545333765901491915063011813001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5619551284768066870421950754288291079743672720196679725789624830225402404847537014335522422545333765901491915063011813001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30864192531229228955875060132023234407347367449645077410178240906383014463047518588292398651060910514007680649 : Int) * 5619551284768066870421950754288291079743672720196679725789624830225402404847537014335522422545333765901491915063011813001 = (30864192531229228955875060132023234407347367449645077410178240906383014463047518588292398651060910514007680649 : Int) * 5619551284768066870421950754288291079743672720196679725789624830225402404847537014335522422545333765901491915063011813001 := rfl
  have hBridge19 : (q11EdgeS000G030082P00LogP4 * (q11EdgeS000G030082P00LogY ^ 2)) = q11EdgeS000G030082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P00LogY ^ 2) 4 q11EdgeS000G030082P00LogP4 q11EdgeS000G030082P00LogP5 q11EdgeS000G030082P00LogP4_exact hBridge19
theorem q11EdgeS000G030082P00LogP6_exact : (q11EdgeS000G030082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P00LogP6 := by
  have hBridge1 : q11EdgeS000G030082P00LogP6 = N3.frac (243975323951123576019841820565072587929049391923744237705451544266724842286984238724514335399918181691778412361660505365446537551921) (7936736588606419447217783739873632641665176672556642696645237997418608381394675538507529238719415647081451871285463693185574194647482634146455601) := rfl
  have hBridge2 : q11EdgeS000G030082P00LogP5 = N3.frac (30864192531229228955875060132023234407347367449645077410178240906383014463047518588292398651060910514007680649) (5619551284768066870421950754288291079743672720196679725789624830225402404847537014335522422545333765901491915063011813001) := rfl
  have hBridge3 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hInt4 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge8 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge10 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge9.trans hBridge8
  have hInt11 : (5619551284768066870421950754288291079743672720196679725789624830225402404847537014335522422545333765901491915063011813001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7936736588606419447217783739873632641665176672556642696645237997418608381394675538507529238719415647081451871285463693185574194647482634146455601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30864192531229228955875060132023234407347367449645077410178240906383014463047518588292398651060910514007680649 : Int) * (7904801776500801421929 : Int) * (7936736588606419447217783739873632641665176672556642696645237997418608381394675538507529238719415647081451871285463693185574194647482634146455601 : Int) = (243975323951123576019841820565072587929049391923744237705451544266724842286984238724514335399918181691778412361660505365446537551921 : Int) * 5619551284768066870421950754288291079743672720196679725789624830225402404847537014335522422545333765901491915063011813001 * 1412343474846317500842601 := rfl
  have hBridge15 : (q11EdgeS000G030082P00LogP5 * (q11EdgeS000G030082P00LogY ^ 2)) = N3.frac (243975323951123576019841820565072587929049391923744237705451544266724842286984238724514335399918181691778412361660505365446537551921) (7936736588606419447217783739873632641665176672556642696645237997418608381394675538507529238719415647081451871285463693185574194647482634146455601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7936736588606419447217783739873632641665176672556642696645237997418608381394675538507529238719415647081451871285463693185574194647482634146455601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7936736588606419447217783739873632641665176672556642696645237997418608381394675538507529238719415647081451871285463693185574194647482634146455601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (243975323951123576019841820565072587929049391923744237705451544266724842286984238724514335399918181691778412361660505365446537551921 : Int) * 7936736588606419447217783739873632641665176672556642696645237997418608381394675538507529238719415647081451871285463693185574194647482634146455601 = (243975323951123576019841820565072587929049391923744237705451544266724842286984238724514335399918181691778412361660505365446537551921 : Int) * 7936736588606419447217783739873632641665176672556642696645237997418608381394675538507529238719415647081451871285463693185574194647482634146455601 := rfl
  have hBridge19 : (q11EdgeS000G030082P00LogP5 * (q11EdgeS000G030082P00LogY ^ 2)) = q11EdgeS000G030082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P00LogY ^ 2) 5 q11EdgeS000G030082P00LogP5 q11EdgeS000G030082P00LogP6 q11EdgeS000G030082P00LogP5_exact hBridge19
def q11EdgeS000G030082P00LogPositive : QI := ⟨((105566849867 : Rat) / 68719476736), ((844534798937 : Rat) / 549755813888)⟩
theorem q11EdgeS000G030082P00LogPositive_exact : logPos q11EdgeS000G030082P00LogArgument q11EdgeS000G030082P00LogK = q11EdgeS000G030082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082P00LogArgument q11EdgeS000G030082P00LogK q11EdgeS000G030082P00LogDown q11EdgeS000G030082P00LogUp q11EdgeS000G030082P00LogY q11EdgeS000G030082P00LogH0 q11EdgeS000G030082P00LogP6 q11EdgeS000G030082P00LogPositive
    q11EdgeS000G030082P00LogDown_exact q11EdgeS000G030082P00LogUp_exact q11EdgeS000G030082P00LogY_exact q11EdgeS000G030082P00LogH0_exact q11EdgeS000G030082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P00LogDown = N3.frac (638664766061) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G030082P00LogUp = N3.frac (1277329532123) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082P00LogY = N3.frac (88908952173) (1188420579949) := rfl
  have hBridge7 : q11EdgeS000G030082P00LogH0 = N3.frac (2167577231317212329690722868650813759682944027850087980244082277930586748578551993125175243062256707550243302957142231377772) (2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385) := rfl
  have hBridge8 : q11EdgeS000G030082P00LogP6 = N3.frac (243975323951123576019841820565072587929049391923744237705451544266724842286984238724514335399918181691778412361660505365446537551921) (7936736588606419447217783739873632641665176672556642696645237997418608381394675538507529238719415647081451871285463693185574194647482634146455601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638664766061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638664766060 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188420579949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188420579948 rfl
  have hInt15 : (0 : Int) * 1188420579949 ≤ (88908952173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88908952173 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G030082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88908952173 : Int) * (2167577231317212329690722868650813759682944027850087980244082277930586748578551993125175243062256707550243302957142231377772 : Int) * (2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365 : Int) = (192717020390465788812158387410672561597181186215959452249363280114807430643198054890360030487665831673033029817130108118324830643298556 : Int) * 1188420579949 * 2163527244635705745112451040400992065701313997275721694429005559636779925866301750519176132679953499872074387299259548005385 := rfl
  have hBridge21 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogH0) = N3.frac (192717020390465788812158387410672561597181186215959452249363280114807430643198054890360030487665831673033029817130108118324830643298556) (2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (192717020390465788812158387410672561597181186215959452249363280114807430643198054890360030487665831673033029817130108118324830643298556 : Int) * (2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365 : Int) = (385434040780931577624316774821345123194362372431918904498726560229614861286396109780720060975331663346066059634260216236649661286597112 : Int) * 1 * 2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogH0)) = N3.frac (385434040780931577624316774821345123194362372431918904498726560229614861286396109780720060975331663346066059634260216236649661286597112) (2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7936736588606419447217783739873632641665176672556642696645237997418608381394675538507529238719415647081451871285463693185574194647482634146455601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9432181099534088825166910546647084659981106162277311386099509017601353937541572484933801779782002409390924142114002062388983483683529923685236955943199344349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88908952173 : Int) * (243975323951123576019841820565072587929049391923744237705451544266724842286984238724514335399918181691778412361660505365446537551921 : Int) * (9432181099534088825166910546647084659981106162277311386099509017601353937541572484933801779782002409390924142114002062388983483683529923685236955943199344349 : Int) = (21691590408562627409960846123645286554457189503902908893238334610579231358244449621162659568724206444147451091976745850399496093992192693274333 : Int) * 1188420579949 * 7936736588606419447217783739873632641665176672556642696645237997418608381394675538507529238719415647081451871285463693185574194647482634146455601 := rfl
  have hBridge31 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogP6) = N3.frac (21691590408562627409960846123645286554457189503902908893238334610579231358244449621162659568724206444147451091976745850399496093992192693274333) (9432181099534088825166910546647084659981106162277311386099509017601353937541572484933801779782002409390924142114002062388983483683529923685236955943199344349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188420579949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88908952173 : Int) * (88908952173 : Int) * (1412343474846317500842601 : Int) = (7904801776500801421929 : Int) * 1188420579949 * 1188420579949 := rfl
  have hBridge36 : (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) = N3.frac (7904801776500801421929) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G030082P00LogY ^ 2) = (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogY) := pow_two q11EdgeS000G030082P00LogY
  have hBridge38 : (q11EdgeS000G030082P00LogY ^ 2) = N3.frac (7904801776500801421929) (1412343474846317500842601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1412343474846317500842601 - (7904801776500801421929 : Int) * 1) * (1412343474846317500842601 : Int) = (1404438673069816699420672 : Int) * 1 * 1412343474846317500842601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G030082P00LogY ^ 2)) = N3.frac (1404438673069816699420672) (1412343474846317500842601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9432181099534088825166910546647084659981106162277311386099509017601353937541572484933801779782002409390924142114002062388983483683529923685236955943199344349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1412343474846317500842601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9379389747260529835010101246673973834283439564353804351955858515689364326310351256641560991746894830389098573983056935609391207050451223657199017973124169728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1404438673069816699420672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21691590408562627409960846123645286554457189503902908893238334610579231358244449621162659568724206444147451091976745850399496093992192693274333 : Int) * 1412343474846317500842601 * (9379389747260529835010101246673973834283439564353804351955858515689364326310351256641560991746894830389098573983056935609391207050451223657199017973124169728 : Int) = (21691590408562627409960846123645286554457189503902908893238334610579231358244449621162659568724206444147451091976745850399496093992192693274333 : Int) * 9432181099534088825166910546647084659981106162277311386099509017601353937541572484933801779782002409390924142114002062388983483683529923685236955943199344349 * (1404438673069816699420672 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogP6) / ((1 : Rat) - (q11EdgeS000G030082P00LogY ^ 2))) = N3.frac (21691590408562627409960846123645286554457189503902908893238334610579231358244449621162659568724206444147451091976745850399496093992192693274333) (9379389747260529835010101246673973834283439564353804351955858515689364326310351256641560991746894830389098573983056935609391207050451223657199017973124169728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9379389747260529835010101246673973834283439564353804351955858515689364326310351256641560991746894830389098573983056935609391207050451223657199017973124169728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4689694873630264917505050623336986917141719782176902175977929257844682163155175628320780495873447415194549286991528467804695603525225611828599508986562084864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21691590408562627409960846123645286554457189503902908893238334610579231358244449621162659568724206444147451091976745850399496093992192693274333 : Int) * (4689694873630264917505050623336986917141719782176902175977929257844682163155175628320780495873447415194549286991528467804695603525225611828599508986562084864 : Int) = (21691590408562627409960846123645286554457189503902908893238334610579231358244449621162659568724206444147451091976745850399496093992192693274333 : Int) * 1 * 9379389747260529835010101246673973834283439564353804351955858515689364326310351256641560991746894830389098573983056935609391207050451223657199017973124169728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogP6) / ((1 : Rat) - (q11EdgeS000G030082P00LogY ^ 2)))) = N3.frac (21691590408562627409960846123645286554457189503902908893238334610579231358244449621162659568724206444147451091976745850399496093992192693274333) (4689694873630264917505050623336986917141719782176902175977929257844682163155175628320780495873447415194549286991528467804695603525225611828599508986562084864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G030082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G030082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G030082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G030082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277329532123 : Int) * 549755813888 - (638664766061 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G030082P00LogUp - q11EdgeS000G030082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277329532122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638664766061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1277329532122 : Int) = (1 : Int) * 1099511627776 * (638664766061 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G030082P00LogUp - q11EdgeS000G030082P00LogDown) / q11EdgeS000G030082P00LogDown) = N3.frac (1) (1277329532122) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4689694873630264917505050623336986917141719782176902175977929257844682163155175628320780495873447415194549286991528467804695603525225611828599508986562084864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((385434040780931577624316774821345123194362372431918904498726560229614861286396109780720060975331663346066059634260216236649661286597112 : Int) * 4689694873630264917505050623336986917141719782176902175977929257844682163155175628320780495873447415194549286991528467804695603525225611828599508986562084864 - (21691590408562627409960846123645286554457189503902908893238334610579231358244449621162659568724206444147451091976745850399496093992192693274333 : Int) * 2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365) * (257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520 : Int) = (38665605199306604187826763159758013929523273006256617782807945948740328935759983611851612008061993182201091827123831306676427086576836350437299401939631933061 : Int) * 2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365 * 4689694873630264917505050623336986917141719782176902175977929257844682163155175628320780495873447415194549286991528467804695603525225611828599508986562084864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogP6) / ((1 : Rat) - (q11EdgeS000G030082P00LogY ^ 2))))) = N3.frac (38665605199306604187826763159758013929523273006256617782807945948740328935759983611851612008061993182201091827123831306676427086576836350437299401939631933061) (257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G030082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24598428540197808309819963863709857982902010728810274093512164037843467614510980563892643668464623244829197958424955914426637477291813721711442279268352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((38665605199306604187826763159758013929523273006256617782807945948740328935759983611851612008061993182201091827123831306676427086576836350437299401939631933061 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520) * (24598428540197808309819963863709857982902010728810274093512164037843467614510980563892643668464623244829197958424955914426637477291813721711442279268352000000000000000000000 : Int) = (37788102238375071458023272495937656247896411672426747606488726342847284715796434549568760236828158578839462584671932822057011881835918398504194627964655103712394413439544693 : Int) * 257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogP6) / ((1 : Rat) - (q11EdgeS000G030082P00LogY ^ 2))))) + ((q11EdgeS000G030082P00LogK : Rat) * L2.lo)) = N3.frac (37788102238375071458023272495937656247896411672426747606488726342847284715796434549568760236828158578839462584671932822057011881835918398504194627964655103712394413439544693) (24598428540197808309819963863709857982902010728810274093512164037843467614510980563892643668464623244829197958424955914426637477291813721711442279268352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4689694873630264917505050623336986917141719782176902175977929257844682163155175628320780495873447415194549286991528467804695603525225611828599508986562084864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((385434040780931577624316774821345123194362372431918904498726560229614861286396109780720060975331663346066059634260216236649661286597112 : Int) * 4689694873630264917505050623336986917141719782176902175977929257844682163155175628320780495873447415194549286991528467804695603525225611828599508986562084864 + (21691590408562627409960846123645286554457189503902908893238334610579231358244449621162659568724206444147451091976745850399496093992192693274333 : Int) * 2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365) * (257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520 : Int) = (38665605199308990262771705048773109622596873987777608073653375268718585152567147327301018897520321074753651489832687526296544528620380295007638543135892109691 : Int) * 2571180302805427420839450237654215420235703092053764582150839749590887305288911552587833211445189309924322940663854871858835247875025365 * 4689694873630264917505050623336986917141719782176902175977929257844682163155175628320780495873447415194549286991528467804695603525225611828599508986562084864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogP6) / ((1 : Rat) - (q11EdgeS000G030082P00LogY ^ 2))))) = N3.frac (38665605199308990262771705048773109622596873987777608073653375268718585152567147327301018897520321074753651489832687526296544528620380295007638543135892109691) (257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277329532122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38665605199308990262771705048773109622596873987777608073653375268718585152567147327301018897520321074753651489832687526296544528620380295007638543135892109691 : Int) * 1277329532122 + (1 : Int) * 257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520) * (257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520 : Int) = (38665605199510921879917646768979867430822598019529859344820223202049254173155575950950617854316688211862858182086927988286831252349275712027529513427923433851 : Int) * 257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520 * 1277329532122 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogP6) / ((1 : Rat) - (q11EdgeS000G030082P00LogY ^ 2))))) + ((q11EdgeS000G030082P00LogUp - q11EdgeS000G030082P00LogDown) / q11EdgeS000G030082P00LogDown)) = N3.frac (38665605199510921879917646768979867430822598019529859344820223202049254173155575950950617854316688211862858182086927988286831252349275712027529513427923433851) (257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G030082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24598428540197808309819963863709857982902010728810274093512164037843467614510980563892643668464623244829197958424955914426637477291813721711442279268352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((38665605199510921879917646768979867430822598019529859344820223202049254173155575950950617854316688211862858182086927988286831252349275712027529513427923433851 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520) * (24598428540197808309819963863709857982902010728810274093512164037843467614510980563892643668464623244829197958424955914426637477291813721711442279268352000000000000000000000 : Int) = (37788102238394556711605916962845270254151073287973957357894238812076828828645971879954151556503772396891473331580995770024713277570849151549157189369461843337480811181675147 : Int) * 257933218049664570462777784283534280442794588019729619678786109181457518973534659557642927273039607835700210784534065729258258193887408650572972994260914667520 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogP6) / ((1 : Rat) - (q11EdgeS000G030082P00LogY ^ 2))))) + ((q11EdgeS000G030082P00LogUp - q11EdgeS000G030082P00LogDown) / q11EdgeS000G030082P00LogDown)) + ((q11EdgeS000G030082P00LogK : Rat) * L2.hi)) = N3.frac (37788102238394556711605916962845270254151073287973957357894238812076828828645971879954151556503772396891473331580995770024713277570849151549157189369461843337480811181675147) (24598428540197808309819963863709857982902010728810274093512164037843467614510980563892643668464623244829197958424955914426637477291813721711442279268352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24598428540197808309819963863709857982902010728810274093512164037843467614510980563892643668464623244829197958424955914426637477291813721711442279268352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689069597872 : Int) * 24598428540197808309819963863709857982902010728810274093512164037843467614510980563892643668464623244829197958424955914426637477291813721711442279268352000000000000000000000 ≤ (37788102238375071458023272495937656247896411672426747606488726342847284715796434549568760236828158578839462584671932822057011881835918398504194627964655103712394413439544693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6643922828139645304841531276391860487540448821241165476263838722946238870837482760663830410799136496561423250097883657575271154576552692398227861093938067442516368732192768 rfl
  have hInt114 : (37788102238375071458023272495937656247896411672426747606488726342847284715796434549568760236828158578839462584671932822057011881835918398504194627964655103712394413439544693 : Int) * 1099511627776 < ((1689069597872 : Int)+1) * 24598428540197808309819963863709857982902010728810274093512164037843467614510980563892643668464623244829197958424955914426637477291813721711442279268352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17954505712058163004978432587317997495361561907569108617248325314897228743673497803228813257665486748267774708327072256851366322715261029313214418174413932557483631267807231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogP6) / ((1 : Rat) - (q11EdgeS000G030082P00LogY ^ 2))))) + ((q11EdgeS000G030082P00LogK : Rat) * L2.lo))) = N3.frac (1689069597872) 1099511627776 := root129_rdn_cert (1689069597872 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24598428540197808309819963863709857982902010728810274093512164037843467614510980563892643668464623244829197958424955914426637477291813721711442279268352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689069597874 : Int)-1) * 24598428540197808309819963863709857982902010728810274093512164037843467614510980563892643668464623244829197958424955914426637477291813721711442279268352000000000000000000000 < (37788102238394556711605916962845270254151073287973957357894238812076828828645971879954151556503772396891473331580995770024713277570849151549157189369461843337480811181675147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3469757172223390547292008438041640603016940835206210284792834794695399156845617504046112120659143015561587858489480440769489780392993377864197137699731213528542940414083071 rfl
  have hInt118 : (37788102238394556711605916962845270254151073287973957357894238812076828828645971879954151556503772396891473331580995770024713277570849151549157189369461843337480811181675147 : Int) * 1099511627776 ≤ (1689069597874 : Int) * 24598428540197808309819963863709857982902010728810274093512164037843467614510980563892643668464623244829197958424955914426637477291813721711442279268352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21128671367974417762527955425668217379885069893604063808719329243148068457665363059846531547805480229267610099935475473657147696898820343847245141568620786471457059585916928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogP6) / ((1 : Rat) - (q11EdgeS000G030082P00LogY ^ 2))))) + ((q11EdgeS000G030082P00LogUp - q11EdgeS000G030082P00LogDown) / q11EdgeS000G030082P00LogDown)) + ((q11EdgeS000G030082P00LogK : Rat) * L2.hi))) = N3.frac (1689069597874) 1099511627776 := root129_rup_cert (1689069597874 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G030082P00LogPositive.lo = N3.frac (105566849867) (68719476736) := rfl
  have hBridge121 : q11EdgeS000G030082P00LogPositive.hi = N3.frac (844534798937) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689069597872 : Int) * 68719476736 = (105566849867 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogP6) / ((1 : Rat) - (q11EdgeS000G030082P00LogY ^ 2))))) + ((q11EdgeS000G030082P00LogK : Rat) * L2.lo))) = q11EdgeS000G030082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689069597874 : Int) * 549755813888 = (844534798937 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G030082P00LogY * q11EdgeS000G030082P00LogP6) / ((1 : Rat) - (q11EdgeS000G030082P00LogY ^ 2))))) + ((q11EdgeS000G030082P00LogUp - q11EdgeS000G030082P00LogDown) / q11EdgeS000G030082P00LogDown)) + ((q11EdgeS000G030082P00LogK : Rat) * L2.hi))) = q11EdgeS000G030082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G030082P00LogValue : QI := ⟨((105566849867 : Rat) / 68719476736), ((844534798937 : Rat) / 549755813888)⟩
theorem q11EdgeS000G030082P00LogValue_exact : logI q11EdgeS000G030082P00LogArgument = q11EdgeS000G030082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082P00LogArgument q11EdgeS000G030082P00LogK q11EdgeS000G030082P00LogPositive q11EdgeS000G030082P00LogValue q11EdgeS000G030082P00LogK_exact q11EdgeS000G030082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P00LogArgument = N3.frac (297727166250925554238138322848502720401) (64070091735380189716260827910025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64070091735380189716260827910025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64070091735380189716260827910024999999 rfl
  have hInt7 : (0 : Int) * 64070091735380189716260827910025000000 < (297727166250925554238138322848502720401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297727166250925554238138322848502720400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P00LogPositive.lo = N3.frac (105566849867) (68719476736) := rfl
  have hBridge10 : q11EdgeS000G030082P00LogPositive.hi = N3.frac (844534798937) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G030082P00LogValue.lo = N3.frac (105566849867) (68719476736) := rfl
  have hBridge12 : q11EdgeS000G030082P00LogValue.hi = N3.frac (844534798937) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (105566849867 : Int) * 68719476736 = (105566849867 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS000G030082P00LogPositive.lo = q11EdgeS000G030082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844534798937 : Int) * 549755813888 = (844534798937 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G030082P00LogPositive.hi = q11EdgeS000G030082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082P00AtanMagnitude : Rat := ((17249447310216659799 : Rat) / 428641742000000000)
def q11EdgeS000G030082P00AtanReduced : Rat := ((428641742000000000 : Rat) / 17249447310216659799)
def q11EdgeS000G030082P00AtanRatio : Rat := ((428641742000000000 : Rat) / 17249447310216659799)
def q11EdgeS000G030082P00AtanDown : Rat := ((27322416249 : Rat) / 1099511627776)
def q11EdgeS000G030082P00AtanUp : Rat := ((13661208125 : Rat) / 549755813888)
def q11EdgeS000G030082P00AtanIndex : Nat := 0
theorem q11EdgeS000G030082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082P00AtanArgument = q11EdgeS000G030082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082P00AtanArgument = N3.frac (17249447310216659799) (428641742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (0 : Int) * 428641742000000000 ≤ (17249447310216659799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17249447310216659799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082P00AtanMagnitude = N3.frac (17249447310216659799) (428641742000000000) := rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (17249447310216659799 : Int) * 428641742000000000 = (17249447310216659799 : Int) * 428641742000000000 := rfl
  have hBridge11 : q11EdgeS000G030082P00AtanArgument = q11EdgeS000G030082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082P00AtanMagnitude = q11EdgeS000G030082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G030082P00AtanMagnitude = N3.frac (17249447310216659799) (428641742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt5 : (1 : Int) * 428641742000000000 < (17249447310216659799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16820805568216659798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (428641742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17249447310216659799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (17249447310216659799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 428641742000000000 * (17249447310216659799 : Int) = (428641742000000000 : Int) * 1 * (17249447310216659799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082P00AtanMagnitude) = N3.frac (428641742000000000) (17249447310216659799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082P00AtanReduced = N3.frac (428641742000000000) (17249447310216659799) := rfl
  have hInt14 : (17249447310216659799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17249447310216659799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (428641742000000000 : Int) * 17249447310216659799 = (428641742000000000 : Int) * 17249447310216659799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082P00AtanMagnitude) = q11EdgeS000G030082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082P00AtanIndex_exact : atIdx q11EdgeS000G030082P00AtanReduced = q11EdgeS000G030082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G030082P00AtanReduced = N3.frac (428641742000000000) (17249447310216659799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (17249447310216659799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17249447310216659798 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (428641742000000000 : Int) * 8 < (1 : Int) * 17249447310216659799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13820313374216659798 rfl
  have hBridge13 : q11EdgeS000G030082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082P00AtanIndex]
theorem q11EdgeS000G030082P00AtanRatio_exact : (q11EdgeS000G030082P00AtanReduced - (q11EdgeS000G030082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082P00AtanReduced * ((q11EdgeS000G030082P00AtanIndex : Rat) / 4)) = q11EdgeS000G030082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G030082P00AtanReduced = N3.frac (428641742000000000) (17249447310216659799) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (17249447310216659799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17249447310216659799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((428641742000000000 : Int) * 1 - (0 : Int) * 17249447310216659799) * (17249447310216659799 : Int) = (428641742000000000 : Int) * 17249447310216659799 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082P00AtanReduced - ((q11EdgeS000G030082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (428641742000000000) (17249447310216659799) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (17249447310216659799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428641742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 17249447310216659799 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082P00AtanReduced * ((q11EdgeS000G030082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082P00AtanReduced * ((q11EdgeS000G030082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17249447310216659799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17249447310216659799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (428641742000000000 : Int) * 1 * (17249447310216659799 : Int) = (428641742000000000 : Int) * 17249447310216659799 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P00AtanReduced - ((q11EdgeS000G030082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P00AtanReduced * ((q11EdgeS000G030082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (428641742000000000) (17249447310216659799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082P00AtanRatio = N3.frac (428641742000000000) (17249447310216659799) := rfl
  have hInt35 : (17249447310216659799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (17249447310216659799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (428641742000000000 : Int) * 17249447310216659799 = (428641742000000000 : Int) * 17249447310216659799 := rfl
  have hBridge38 : ((q11EdgeS000G030082P00AtanReduced - ((q11EdgeS000G030082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P00AtanReduced * ((q11EdgeS000G030082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082P00AtanDown_exact : rdn q11EdgeS000G030082P00AtanRatio = q11EdgeS000G030082P00AtanDown := by
  have hBridge1 : q11EdgeS000G030082P00AtanRatio = N3.frac (428641742000000000) (17249447310216659799) := rfl
  have hInt2 : 0 < (17249447310216659799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27322416249 : Int) * 17249447310216659799 ≤ (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227216389297326049 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 < ((27322416249 : Int)+1) * 17249447310216659799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13022230920919333749 rfl
  have hBridge5 : (rdn q11EdgeS000G030082P00AtanRatio) = N3.frac (27322416249) 1099511627776 := root129_rdn_cert (27322416249 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27322416249 : Int) * 1099511627776 = (27322416249 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082P00AtanRatio) = q11EdgeS000G030082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082P00AtanUp_exact : rup q11EdgeS000G030082P00AtanRatio = q11EdgeS000G030082P00AtanUp := by
  have hBridge1 : q11EdgeS000G030082P00AtanRatio = N3.frac (428641742000000000) (17249447310216659799) := rfl
  have hInt2 : 0 < (17249447310216659799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27322416250 : Int)-1) * 17249447310216659799 < (428641742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4227216389297326048 rfl
  have hInt4 : (428641742000000000 : Int) * 1099511627776 ≤ (27322416250 : Int) * 17249447310216659799 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13022230920919333750 rfl
  have hBridge5 : (rup q11EdgeS000G030082P00AtanRatio) = N3.frac (27322416250) 1099511627776 := root129_rup_cert (27322416250 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P00AtanUp = N3.frac (13661208125) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27322416250 : Int) * 549755813888 = (13661208125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082P00AtanRatio) = q11EdgeS000G030082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082P00AtanH0 : Rat := ((993961645553476886475401433584410386128055467485404288369554581973947249193019070680585156733717548583881234928723361493517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G030082P00AtanH1 : Rat := ((822050459505307330413778889807939738124761512127762452338706894308977357568040476981196242311698729 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G030082P00AtanH2 : Rat := ((135987246030025415195941917933419958873533451438839732804824357709590917677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G030082P00AtanH3 : Rat := ((16068800688982657614989062822457416685561169711015 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G030082P00AtanH4 : Rat := ((13291465385893768348697927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G030082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P00AtanP1 : Rat := ((746514429683619230001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G030082P00AtanP2 : Rat := ((557283793725859279742567620485160138460001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G030082P00AtanP3 : Rat := ((416020393445183540710282169900062557954768553755633429557690001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G030082P00AtanP4 : Rat := ((310565226749486074725243988194308121126403679724811811304165175485767341491876920001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G030082P00AtanP5 : Rat := ((231841423126456484292536486258699910938987331928639890771953477317825909430355818198134913076347096150001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G030082P00AtanP6 : Rat := ((173072967762285312325034559844777054264339532336379873549997423743216841950414355845155902472213218419793562860304995215380001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G030082P00AtanH6_exact : hsum (-q11EdgeS000G030082P00AtanDown ^ 2) 6 0 = q11EdgeS000G030082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge8 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (-746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082P00AtanH5_exact : hsum (-q11EdgeS000G030082P00AtanDown ^ 2) 5 1 = q11EdgeS000G030082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge8 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (-746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-746514429683619230001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH6)) = q11EdgeS000G030082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P00AtanDown ^ 2) 5 0 q11EdgeS000G030082P00AtanH6 q11EdgeS000G030082P00AtanH5 q11EdgeS000G030082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f07942faca5c8a4 : q11EdgeS000G030082P00AtanH4 = N3.frac (13291465385893768348697927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanH4_exact : hsum (-q11EdgeS000G030082P00AtanDown ^ 2) 4 2 = q11EdgeS000G030082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge8 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (-746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P00AtanH4 = N3.frac (13291465385893768348697927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f07942faca5c8a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-746514429683619230001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-746514429683619230001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH5) = N3.frac (-746514429683619230001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-746514429683619230001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291465385893768348697927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH5)) = N3.frac (13291465385893768348697927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291465385893768348697927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291465385893768348697927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH5)) = q11EdgeS000G030082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P00AtanDown ^ 2) 4 1 q11EdgeS000G030082P00AtanH5 q11EdgeS000G030082P00AtanH4 q11EdgeS000G030082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0e2e2a648ddc8368 : q11EdgeS000G030082P00AtanH3 = N3.frac (16068800688982657614989062822457416685561169711015) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanH3_exact : hsum (-q11EdgeS000G030082P00AtanDown ^ 2) 3 3 = q11EdgeS000G030082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge8 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (-746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P00AtanH3 = N3.frac (16068800688982657614989062822457416685561169711015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e2e2a648ddc8368
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P00AtanH4 = N3.frac (13291465385893768348697927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f07942faca5c8a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-746514429683619230001 : Int) * (13291465385893768348697927 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1102474522467783607352905345956647236298323103 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH4) = N3.frac (-1102474522467783607352905345956647236298323103) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1102474522467783607352905345956647236298323103 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068800688982657614989062822457416685561169711015 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH4)) = N3.frac (16068800688982657614989062822457416685561169711015) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068800688982657614989062822457416685561169711015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068800688982657614989062822457416685561169711015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH4)) = q11EdgeS000G030082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P00AtanDown ^ 2) 3 2 q11EdgeS000G030082P00AtanH4 q11EdgeS000G030082P00AtanH3 q11EdgeS000G030082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bb78115edf794fee : q11EdgeS000G030082P00AtanH2 = N3.frac (135987246030025415195941917933419958873533451438839732804824357709590917677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanH2_exact : hsum (-q11EdgeS000G030082P00AtanDown ^ 2) 2 4 = q11EdgeS000G030082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge8 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (-746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P00AtanH2 = N3.frac (135987246030025415195941917933419958873533451438839732804824357709590917677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bb78115edf794fee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P00AtanH3 = N3.frac (16068800688982657614989062822457416685561169711015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e2e2a648ddc8368
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-746514429683619230001 : Int) * (16068800688982657614989062822457416685561169711015 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-11995591582035636394397924756953369036561724116585394107863957988161015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH3) = N3.frac (-11995591582035636394397924756953369036561724116585394107863957988161015) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-11995591582035636394397924756953369036561724116585394107863957988161015 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135987246030025415195941917933419958873533451438839732804824357709590917677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH3)) = N3.frac (135987246030025415195941917933419958873533451438839732804824357709590917677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135987246030025415195941917933419958873533451438839732804824357709590917677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135987246030025415195941917933419958873533451438839732804824357709590917677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH3)) = q11EdgeS000G030082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P00AtanDown ^ 2) 2 3 q11EdgeS000G030082P00AtanH3 q11EdgeS000G030082P00AtanH2 q11EdgeS000G030082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f5740dbdbeb8ce53 : q11EdgeS000G030082P00AtanH1 = N3.frac (822050459505307330413778889807939738124761512127762452338706894308977357568040476981196242311698729) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanH1_exact : hsum (-q11EdgeS000G030082P00AtanDown ^ 2) 1 5 = q11EdgeS000G030082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge8 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (-746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P00AtanH1 = N3.frac (822050459505307330413778889807939738124761512127762452338706894308977357568040476981196242311698729) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f5740dbdbeb8ce53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P00AtanH2 = N3.frac (135987246030025415195941917933419958873533451438839732804824357709590917677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bb78115edf794fee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-746514429683619230001 : Int) * (135987246030025415195941917933419958873533451438839732804824357709590917677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-101516441414350436101489022445941999093242993182954696968041567525745619168711592548053719627677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH2) = N3.frac (-101516441414350436101489022445941999093242993182954696968041567525745619168711592548053719627677) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-101516441414350436101489022445941999093242993182954696968041567525745619168711592548053719627677 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822050459505307330413778889807939738124761512127762452338706894308977357568040476981196242311698729 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH2)) = N3.frac (822050459505307330413778889807939738124761512127762452338706894308977357568040476981196242311698729) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822050459505307330413778889807939738124761512127762452338706894308977357568040476981196242311698729 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822050459505307330413778889807939738124761512127762452338706894308977357568040476981196242311698729 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH2)) = q11EdgeS000G030082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P00AtanDown ^ 2) 1 4 q11EdgeS000G030082P00AtanH2 q11EdgeS000G030082P00AtanH1 q11EdgeS000G030082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8dfbe70af9674e2a : q11EdgeS000G030082P00AtanH0 = N3.frac (993961645553476886475401433584410386128055467485404288369554581973947249193019070680585156733717548583881234928723361493517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanH0_exact : hsum (-q11EdgeS000G030082P00AtanDown ^ 2) 0 6 = q11EdgeS000G030082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge8 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (-746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P00AtanH0 = N3.frac (993961645553476886475401433584410386128055467485404288369554581973947249193019070680585156733717548583881234928723361493517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8dfbe70af9674e2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P00AtanH1 = N3.frac (822050459505307330413778889807939738124761512127762452338706894308977357568040476981196242311698729) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f5740dbdbeb8ce53
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-746514429683619230001 : Int) * (822050459505307330413778889807939738124761512127762452338706894308977357568040476981196242311698729 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-204557509982920542127447636749185488881262753846764070249270294202085283464789251828304279135516518941486280784423456243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH1) = N3.frac (-204557509982920542127447636749185488881262753846764070249270294202085283464789251828304279135516518941486280784423456243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-204557509982920542127447636749185488881262753846764070249270294202085283464789251828304279135516518941486280784423456243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993961645553476886475401433584410386128055467485404288369554581973947249193019070680585156733717548583881234928723361493517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH1)) = N3.frac (993961645553476886475401433584410386128055467485404288369554581973947249193019070680585156733717548583881234928723361493517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993961645553476886475401433584410386128055467485404288369554581973947249193019070680585156733717548583881234928723361493517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993961645553476886475401433584410386128055467485404288369554581973947249193019070680585156733717548583881234928723361493517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P00AtanDown ^ 2)) * q11EdgeS000G030082P00AtanH1)) = q11EdgeS000G030082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P00AtanDown ^ 2) 0 5 q11EdgeS000G030082P00AtanH1 q11EdgeS000G030082P00AtanH0 q11EdgeS000G030082P00AtanH1_exact hBridge33
theorem q11EdgeS000G030082P00AtanP0_exact : (q11EdgeS000G030082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G030082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_76aec2eb8177e7ca : q11EdgeS000G030082P00AtanP1 = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanP1_exact : (q11EdgeS000G030082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G030082P00AtanP1 = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76aec2eb8177e7ca
  have hBridge2 : q11EdgeS000G030082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge10 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (746514429683619230001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P00AtanP0 * (q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (746514429683619230001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (746514429683619230001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P00AtanP0 * (q11EdgeS000G030082P00AtanDown ^ 2)) = q11EdgeS000G030082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P00AtanDown ^ 2) 0 q11EdgeS000G030082P00AtanP0 q11EdgeS000G030082P00AtanP1 q11EdgeS000G030082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a284f3e82b62af8b : q11EdgeS000G030082P00AtanP2 = N3.frac (557283793725859279742567620485160138460001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanP2_exact : (q11EdgeS000G030082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G030082P00AtanP2 = N3.frac (557283793725859279742567620485160138460001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a284f3e82b62af8b
  have hBridge2 : q11EdgeS000G030082P00AtanP1 = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76aec2eb8177e7ca
  have hBridge3 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge10 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (746514429683619230001 : Int) * (746514429683619230001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (557283793725859279742567620485160138460001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P00AtanP1 * (q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (557283793725859279742567620485160138460001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (557283793725859279742567620485160138460001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (557283793725859279742567620485160138460001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P00AtanP1 * (q11EdgeS000G030082P00AtanDown ^ 2)) = q11EdgeS000G030082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P00AtanDown ^ 2) 1 q11EdgeS000G030082P00AtanP1 q11EdgeS000G030082P00AtanP2 q11EdgeS000G030082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_00ec87256b379f2f : q11EdgeS000G030082P00AtanP3 = N3.frac (416020393445183540710282169900062557954768553755633429557690001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanP3_exact : (q11EdgeS000G030082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G030082P00AtanP3 = N3.frac (416020393445183540710282169900062557954768553755633429557690001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00ec87256b379f2f
  have hBridge2 : q11EdgeS000G030082P00AtanP2 = N3.frac (557283793725859279742567620485160138460001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a284f3e82b62af8b
  have hBridge3 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge10 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (557283793725859279742567620485160138460001 : Int) * (746514429683619230001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (416020393445183540710282169900062557954768553755633429557690001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P00AtanP2 * (q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (416020393445183540710282169900062557954768553755633429557690001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (416020393445183540710282169900062557954768553755633429557690001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (416020393445183540710282169900062557954768553755633429557690001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P00AtanP2 * (q11EdgeS000G030082P00AtanDown ^ 2)) = q11EdgeS000G030082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P00AtanDown ^ 2) 2 q11EdgeS000G030082P00AtanP2 q11EdgeS000G030082P00AtanP3 q11EdgeS000G030082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_971e17577352d15d : q11EdgeS000G030082P00AtanP4 = N3.frac (310565226749486074725243988194308121126403679724811811304165175485767341491876920001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanP4_exact : (q11EdgeS000G030082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G030082P00AtanP4 = N3.frac (310565226749486074725243988194308121126403679724811811304165175485767341491876920001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_971e17577352d15d
  have hBridge2 : q11EdgeS000G030082P00AtanP3 = N3.frac (416020393445183540710282169900062557954768553755633429557690001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00ec87256b379f2f
  have hBridge3 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge10 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (416020393445183540710282169900062557954768553755633429557690001 : Int) * (746514429683619230001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (310565226749486074725243988194308121126403679724811811304165175485767341491876920001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P00AtanP3 * (q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (310565226749486074725243988194308121126403679724811811304165175485767341491876920001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310565226749486074725243988194308121126403679724811811304165175485767341491876920001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (310565226749486074725243988194308121126403679724811811304165175485767341491876920001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P00AtanP3 * (q11EdgeS000G030082P00AtanDown ^ 2)) = q11EdgeS000G030082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P00AtanDown ^ 2) 3 q11EdgeS000G030082P00AtanP3 q11EdgeS000G030082P00AtanP4 q11EdgeS000G030082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_57bc59952ebd65d1 : q11EdgeS000G030082P00AtanP5 = N3.frac (231841423126456484292536486258699910938987331928639890771953477317825909430355818198134913076347096150001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanP5_exact : (q11EdgeS000G030082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G030082P00AtanP5 = N3.frac (231841423126456484292536486258699910938987331928639890771953477317825909430355818198134913076347096150001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57bc59952ebd65d1
  have hBridge2 : q11EdgeS000G030082P00AtanP4 = N3.frac (310565226749486074725243988194308121126403679724811811304165175485767341491876920001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_971e17577352d15d
  have hBridge3 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge10 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (310565226749486074725243988194308121126403679724811811304165175485767341491876920001 : Int) * (746514429683619230001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (231841423126456484292536486258699910938987331928639890771953477317825909430355818198134913076347096150001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P00AtanP4 * (q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (231841423126456484292536486258699910938987331928639890771953477317825909430355818198134913076347096150001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231841423126456484292536486258699910938987331928639890771953477317825909430355818198134913076347096150001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (231841423126456484292536486258699910938987331928639890771953477317825909430355818198134913076347096150001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P00AtanP4 * (q11EdgeS000G030082P00AtanDown ^ 2)) = q11EdgeS000G030082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P00AtanDown ^ 2) 4 q11EdgeS000G030082P00AtanP4 q11EdgeS000G030082P00AtanP5 q11EdgeS000G030082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fb56b349300a57ea : q11EdgeS000G030082P00AtanP6 = N3.frac (173072967762285312325034559844777054264339532336379873549997423743216841950414355845155902472213218419793562860304995215380001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanP6_exact : (q11EdgeS000G030082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G030082P00AtanP6 = N3.frac (173072967762285312325034559844777054264339532336379873549997423743216841950414355845155902472213218419793562860304995215380001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fb56b349300a57ea
  have hBridge2 : q11EdgeS000G030082P00AtanP5 = N3.frac (231841423126456484292536486258699910938987331928639890771953477317825909430355818198134913076347096150001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57bc59952ebd65d1
  have hBridge3 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27322416249 : Int) * (27322416249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (746514429683619230001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P00AtanDown ^ 2) = (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanDown) := pow_two q11EdgeS000G030082P00AtanDown
  have hBridge10 : (q11EdgeS000G030082P00AtanDown ^ 2) = N3.frac (746514429683619230001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (231841423126456484292536486258699910938987331928639890771953477317825909430355818198134913076347096150001 : Int) * (746514429683619230001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (173072967762285312325034559844777054264339532336379873549997423743216841950414355845155902472213218419793562860304995215380001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P00AtanP5 * (q11EdgeS000G030082P00AtanDown ^ 2)) = N3.frac (173072967762285312325034559844777054264339532336379873549997423743216841950414355845155902472213218419793562860304995215380001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173072967762285312325034559844777054264339532336379873549997423743216841950414355845155902472213218419793562860304995215380001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (173072967762285312325034559844777054264339532336379873549997423743216841950414355845155902472213218419793562860304995215380001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P00AtanP5 * (q11EdgeS000G030082P00AtanDown ^ 2)) = q11EdgeS000G030082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P00AtanDown ^ 2) 5 q11EdgeS000G030082P00AtanP5 q11EdgeS000G030082P00AtanP6 q11EdgeS000G030082P00AtanP5_exact hBridge19
def q11EdgeS000G030082P00AtanSeries : QI := ⟨((426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239 : Rat) / (5005 * 2 ^ 520)), ((426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G030082P00AtanShifted : QI := ⟨((426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239 : Rat) / (5005 * 2 ^ 520)), ((426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G030082P00AtanPositive : QI := ⟨((506556476040353126657465214962360154514978281548602836680668574235166907404636616640732707273888046068940857438546910932873330464933961690640309743076240321725945858278374923 : Rat) / (95462799072265625 * 2 ^ 520)), ((506556476040651137513785948529097717735606931747803802198745223626176330195907461120820601462204646530048202118433120007772510622168535463940635564079374186096574835653263861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G030082P00AtanValue : QI := ⟨((849896015865 : Rat) / 549755813888), ((424948007933 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ff3e0d6c73146f30 : q11EdgeS000G030082P00AtanSeries.lo = N3.frac (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46bc49bcd8121a61 : q11EdgeS000G030082P00AtanSeries.hi = N3.frac (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanSeries_exact : atser q11EdgeS000G030082P00AtanRatio = q11EdgeS000G030082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082P00AtanRatio q11EdgeS000G030082P00AtanDown q11EdgeS000G030082P00AtanUp q11EdgeS000G030082P00AtanH0 q11EdgeS000G030082P00AtanP6 q11EdgeS000G030082P00AtanSeries
    q11EdgeS000G030082P00AtanDown_exact q11EdgeS000G030082P00AtanUp_exact q11EdgeS000G030082P00AtanH0_exact q11EdgeS000G030082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P00AtanDown = N3.frac (27322416249) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G030082P00AtanUp = N3.frac (13661208125) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G030082P00AtanH0 = N3.frac (993961645553476886475401433584410386128055467485404288369554581973947249193019070680585156733717548583881234928723361493517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8dfbe70af9674e2a
  have hBridge7 : q11EdgeS000G030082P00AtanP6 = N3.frac (173072967762285312325034559844777054264339532336379873549997423743216841950414355845155902472213218419793562860304995215380001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fb56b349300a57ea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27322416249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27322416249 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27322416249 : Int) * (993961645553476886475401433584410386128055467485404288369554581973947249193019070680585156733717548583881234928723361493517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (27157433815353095481481436467764588647029546899596501298882599827417378816020196394130099375169536115604683592702737528896369788957733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanH0) = N3.frac (27157433815353095481481436467764588647029546899596501298882599827417378816020196394130099375169536115604683592702737528896369788957733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27322416249 : Int) * (173072967762285312325034559844777054264339532336379873549997423743216841950414355845155902472213218419793562860304995215380001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4728771666650917386843564227389499505214345179560566390919014924389806246036466048426555757645057709945553745120000118368565794032036249 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanP6) = N3.frac (4728771666650917386843564227389499505214345179560566390919014924389806246036466048426555757645057709945553745120000118368565794032036249) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4728771666650917386843564227389499505214345179560566390919014924389806246036466048426555757645057709945553745120000118368565794032036249 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4728771666650917386843564227389499505214345179560566390919014924389806246036466048426555757645057709945553745120000118368565794032036249 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanP6) / (13 : Rat)) = N3.frac (4728771666650917386843564227389499505214345179560566390919014924389806246036466048426555757645057709945553745120000118368565794032036249) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27157433815353095481481436467764588647029546899596501298882599827417378816020196394130099375169536115604683592702737528896369788957733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4728771666650917386843564227389499505214345179560566390919014924389806246036466048426555757645057709945553745120000118368565794032036249 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanH0) - ((q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanP6) / (13 : Rat))) = N3.frac (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27157433815353095481481436467764588647029546899596501298882599827417378816020196394130099375169536115604683592702737528896369788957733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4728771666650917386843564227389499505214345179560566390919014924389806246036466048426555757645057709945553745120000118368565794032036249 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (426807198140125229210462365477333761689144033097099665158902208943749170110171345786584099078250810962095951207506567097086435827927527388370540458966588722969 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanH0) + ((q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanP6) / (13 : Rat))) = N3.frac (426807198140125229210462365477333761689144033097099665158902208943749170110171345786584099078250810962095951207506567097086435827927527388370540458966588722969) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13661208125 : Int) * 1099511627776 - (27322416249 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G030082P00AtanUp - q11EdgeS000G030082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((426807198140125229210462365477333761689144033097099665158902208943749170110171345786584099078250810962095951207506567097086435827927527388370540458966588722969 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanH0) + ((q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P00AtanUp - q11EdgeS000G030082P00AtanDown)) = N3.frac (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082P00AtanSeries.lo = N3.frac (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff3e0d6c73146f30
  have hBridge52 : q11EdgeS000G030082P00AtanSeries.hi = N3.frac (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46bc49bcd8121a61
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanH0) - ((q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanP6) / (13 : Rat))) = q11EdgeS000G030082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanH0) + ((q11EdgeS000G030082P00AtanDown * q11EdgeS000G030082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P00AtanUp - q11EdgeS000G030082P00AtanDown)) = q11EdgeS000G030082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3e8155fc5d84127b : q11EdgeS000G030082P00AtanShifted.lo = N3.frac (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f3cb7e691f19bcd : q11EdgeS000G030082P00AtanShifted.hi = N3.frac (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanShifted_exact : atanS q11EdgeS000G030082P00AtanReduced = q11EdgeS000G030082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082P00AtanReduced q11EdgeS000G030082P00AtanRatio q11EdgeS000G030082P00AtanIndex q11EdgeS000G030082P00AtanSeries q11EdgeS000G030082P00AtanShifted
    q11EdgeS000G030082P00AtanIndex_exact q11EdgeS000G030082P00AtanRatio_exact q11EdgeS000G030082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P00AtanSeries.lo = N3.frac (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff3e0d6c73146f30
  have hBridge5 : q11EdgeS000G030082P00AtanSeries.hi = N3.frac (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46bc49bcd8121a61
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082P00AtanSeries.lo) = N3.frac (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082P00AtanSeries.hi) = N3.frac (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082P00AtanShifted.lo = N3.frac (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e8155fc5d84127b
  have hBridge17 : q11EdgeS000G030082P00AtanShifted.hi = N3.frac (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f3cb7e691f19bcd
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082P00AtanSeries.lo) = q11EdgeS000G030082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082P00AtanSeries.hi) = q11EdgeS000G030082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_69da3047288d983f : q11EdgeS000G030082P00AtanPositive.lo = N3.frac (506556476040353126657465214962360154514978281548602836680668574235166907404636616640732707273888046068940857438546910932873330464933961690640309743076240321725945858278374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_669220b3d4a400de : q11EdgeS000G030082P00AtanPositive.hi = N3.frac (506556476040651137513785948529097717735606931747803802198745223626176330195907461120820601462204646530048202118433120007772510622168535463940635564079374186096574835653263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G030082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P00AtanPositive_exact : atanP q11EdgeS000G030082P00AtanMagnitude = q11EdgeS000G030082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082P00AtanMagnitude q11EdgeS000G030082P00AtanReduced q11EdgeS000G030082P00AtanShifted q11EdgeS000G030082P00AtanPositive
    q11EdgeS000G030082P00AtanReduced_exact q11EdgeS000G030082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P00AtanMagnitude = N3.frac (17249447310216659799) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (1 : Int) * 428641742000000000 < (17249447310216659799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16820805568216659798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082P00AtanShifted.lo = N3.frac (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e8155fc5d84127b
  have hBridge24 : q11EdgeS000G030082P00AtanShifted.hi = N3.frac (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f3cb7e691f19bcd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (426807198155749580704793906595398655824258830457371398862940389553799250693096331339377026006952943007928728523161500887349075975519244506645378326924571053849 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506556476040353126657465214962360154514978281548602836680668574235166907404636616640732707273888046068940857438546910932873330464933961690640309743076240321725945858278374923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P00AtanShifted.hi) = N3.frac (506556476040353126657465214962360154514978281548602836680668574235166907404636616640732707273888046068940857438546910932873330464933961690640309743076240321725945858278374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (426807198140125229206821211294012555301274488642009750539887163155487533989163704294803948268802732104807503274119872660428359444185127297226744797561920811239 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506556476040651137513785948529097717735606931747803802198745223626176330195907461120820601462204646530048202118433120007772510622168535463940635564079374186096574835653263861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P00AtanShifted.lo) = N3.frac (506556476040651137513785948529097717735606931747803802198745223626176330195907461120820601462204646530048202118433120007772510622168535463940635564079374186096574835653263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082P00AtanPositive.lo = N3.frac (506556476040353126657465214962360154514978281548602836680668574235166907404636616640732707273888046068940857438546910932873330464933961690640309743076240321725945858278374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69da3047288d983f
  have hBridge46 : q11EdgeS000G030082P00AtanPositive.hi = N3.frac (506556476040651137513785948529097717735606931747803802198745223626176330195907461120820601462204646530048202118433120007772510622168535463940635564079374186096574835653263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_669220b3d4a400de
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506556476040353126657465214962360154514978281548602836680668574235166907404636616640732707273888046068940857438546910932873330464933961690640309743076240321725945858278374923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506556476040353126657465214962360154514978281548602836680668574235166907404636616640732707273888046068940857438546910932873330464933961690640309743076240321725945858278374923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P00AtanShifted.hi) = q11EdgeS000G030082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506556476040651137513785948529097717735606931747803802198745223626176330195907461120820601462204646530048202118433120007772510622168535463940635564079374186096574835653263861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506556476040651137513785948529097717735606931747803802198745223626176330195907461120820601462204646530048202118433120007772510622168535463940635564079374186096574835653263861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P00AtanShifted.lo) = q11EdgeS000G030082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082P00AtanValue_exact : atanI q11EdgeS000G030082P00AtanArgument = q11EdgeS000G030082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082P00AtanArgument q11EdgeS000G030082P00AtanMagnitude q11EdgeS000G030082P00AtanPositive q11EdgeS000G030082P00AtanValue
    q11EdgeS000G030082P00AtanMagnitude_exact q11EdgeS000G030082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P00AtanArgument = N3.frac (17249447310216659799) (428641742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (428641742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428641741999999999 rfl
  have hInt7 : (0 : Int) * 428641742000000000 ≤ (17249447310216659799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17249447310216659799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P00AtanPositive.lo = N3.frac (506556476040353126657465214962360154514978281548602836680668574235166907404636616640732707273888046068940857438546910932873330464933961690640309743076240321725945858278374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69da3047288d983f
  have hBridge10 : q11EdgeS000G030082P00AtanPositive.hi = N3.frac (506556476040651137513785948529097717735606931747803802198745223626176330195907461120820601462204646530048202118433120007772510622168535463940635564079374186096574835653263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_669220b3d4a400de
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1699792031730 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506556476040353126657465214962360154514978281548602836680668574235166907404636616640732707273888046068940857438546910932873330464933961690640309743076240321725945858278374923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 230564070190744690846765463243059310966831927550944765761233951883018767887154931614530803514075691612645561543160995001082966412674601684078842500722620408901416527748661248 rfl
  have hInt13 : (506556476040353126657465214962360154514978281548602836680668574235166907404636616640732707273888046068940857438546910932873330464933961690640309743076240321725945858278374923 : Int) * 1099511627776 < ((1699792031730 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 97102329659659110341554825409383364170053941257966019666043514063404225132952991329284532727747314518158195538007768106939680967568526160559343110973917191098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G030082P00AtanPositive.lo) = N3.frac (1699792031730) 1099511627776 := root129_rdn_cert (1699792031730 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1699792031732 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506556476040651137513785948529097717735606931747803802198745223626176330195907461120820601462204646530048202118433120007772510622168535463940635564079374186096574835653263861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 230564072068470311960465641107732838375106310073337904978766038920995472858631967218751121507021413932621190858252909661926151179431125001759981300405559487319828135344603135 rfl
  have hInt17 : (506556476040651137513785948529097717735606931747803802198745223626176330195907461120820601462204646530048202118433120007772510622168535463940635564079374186096574835653263861 : Int) * 1099511627776 ≤ (1699792031732 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 97102327781933489227854647544709836761779558735572880448511427025427520161475955725064214734801592198182566222915853446096496200812002842878204311290978112680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G030082P00AtanPositive.hi) = N3.frac (1699792031732) 1099511627776 := root129_rup_cert (1699792031732 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082P00AtanValue.lo = N3.frac (849896015865) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G030082P00AtanValue.hi = N3.frac (424948007933) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699792031730 : Int) * 549755813888 = (849896015865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082P00AtanPositive.lo) = q11EdgeS000G030082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699792031732 : Int) * 274877906944 = (424948007933 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082P00AtanPositive.hi) = q11EdgeS000G030082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082P00 : EV := ⟨⟨((-458449969917 : Rat) / 1099511627776), ((-229224984957 : Rat) / 549755813888)⟩, ⟨((105566849867 : Rat) / 137438953472), ((844534798937 : Rat) / 1099511627776)⟩, ⟨((849896015865 : Rat) / 549755813888), ((424948007933 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G030082P00AtU_exact : edge q11EdgeS000G030082P00U q11EdgeS000G030082Y = q11EdgeS000G030082P00 := by
  refine q11Edge082_exact q11EdgeS000G030082P00U q11EdgeS000G030082Y q11EdgeS000G030082P00LogArgument q11EdgeS000G030082P00AtanArgument q11EdgeS000G030082P00LogValue q11EdgeS000G030082P00AtanValue q11EdgeS000G030082P00
    q11EdgeS000G030082P00LogArgument_exact q11EdgeS000G030082P00AtanArgument_exact q11EdgeS000G030082P00LogValue_exact q11EdgeS000G030082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P00U = N3.frac (17249447310216659799) (8004379534691005000) := rfl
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
  have hInt18 : (0 : Int) * 8004379534691005000 ≤ (17249447310216659799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17249447310216659799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082P00LogValue.lo = N3.frac (105566849867) (68719476736) := rfl
  have hBridge25 : q11EdgeS000G030082P00LogValue.hi = N3.frac (844534798937) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (105566849867 : Int) * (137438953472 : Int) = (105566849867 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.lo) = N3.frac (105566849867) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844534798937 : Int) * (1099511627776 : Int) = (844534798937 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.hi) = N3.frac (844534798937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082P00AtanValue.lo = N3.frac (849896015865) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G030082P00AtanValue.hi = N3.frac (424948007933) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((105566849867 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-31872103605 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.lo) - (1 : Rat)) = N3.frac (-31872103605) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220022709288125209218383872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17249447310216659799 : Int) * (-31872103605 : Int) * (220022709288125209218383872000 : Int) = (-109955234360042791222153295079 : Int) * 8004379534691005000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS000G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.lo) - (1 : Rat))) = N3.frac (-109955234360042791222153295079) (220022709288125209218383872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (849896015865 : Int) * (6875709665253912788074496 : Int) = (569220169936301932546875 : Int) * 1600875906938201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082P00AtanValue.lo) = N3.frac (569220169936301932546875) (6875709665253912788074496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220022709288125209218383872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6875709665253912788074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220022709288125209218383872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-109955234360042791222153295079 : Int) * 6875709665253912788074496 + (569220169936301932546875 : Int) * 220022709288125209218383872000) * (220022709288125209218383872000 : Int) = (-91740188922081129380653295079 : Int) * 220022709288125209218383872000 * 6875709665253912788074496 := rfl
  have hBridge57 : ((q11EdgeS000G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P00AtanValue.lo)) = N3.frac (-91740188922081129380653295079) (220022709288125209218383872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844534798937 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254976828839 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.hi) - (1 : Rat)) = N3.frac (-254976828839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (17249447310216659799 : Int) * (-254976828839 : Int) * (8800908371525008368735354880000 : Int) = (-4398209374384462201575915143361 : Int) * 8004379534691005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.hi) - (1 : Rat))) = N3.frac (-4398209374384462201575915143361) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3437854832626956394037248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (424948007933 : Int) * (3437854832626956394037248 : Int) = (284610084968485842634375 : Int) * 1600875906938201 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082P00AtanValue.hi) = N3.frac (284610084968485842634375) (3437854832626956394037248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3437854832626956394037248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8800908371525008368735354880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4398209374384462201575915143361 : Int) * 3437854832626956394037248 + (284610084968485842634375 : Int) * 8800908371525008368735354880000) * (8800908371525008368735354880000 : Int) = (-3669607556865138444431915143361 : Int) * 8800908371525008368735354880000 * 3437854832626956394037248 := rfl
  have hBridge77 : ((q11EdgeS000G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P00AtanValue.hi)) = N3.frac (-3669607556865138444431915143361) (8800908371525008368735354880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220022709288125209218383872000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-458449969917 : Int) * 220022709288125209218383872000 ≤ (-91740188922081129380653295079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653256642854007148638109696 rfl
  have hInt80 : (-91740188922081129380653295079 : Int) * 1099511627776 < ((-458449969917 : Int)+1) * 220022709288125209218383872000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217369452645271202069745762303 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P00AtanValue.lo))) = N3.frac (-458449969917) 1099511627776 := root129_rdn_cert (-458449969917 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8800908371525008368735354880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-458449969914 : Int)-1) * 8800908371525008368735354880000 < (-3669607556865138444431915143361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412874571915128450890925604863 rfl
  have hInt84 : (-3669607556865138444431915143361 : Int) * 1099511627776 ≤ (-458449969914 : Int) * 8800908371525008368735354880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6388033799609879917844429275136 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P00AtanValue.hi))) = N3.frac (-458449969914) 1099511627776 := root129_rup_cert (-458449969914 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082P00.g.lo = N3.frac (-458449969917) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-458449969917 : Int) * 1099511627776 = (-458449969917 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P00AtanValue.lo))) = q11EdgeS000G030082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082P00.g.hi = N3.frac (-229224984957) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-458449969914 : Int) * 549755813888 = (-229224984957 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P00AtanValue.hi))) = q11EdgeS000G030082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082P00.l.lo = N3.frac (105566849867) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (105566849867 : Int) * 137438953472 = (105566849867 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.lo) = q11EdgeS000G030082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082P00.l.hi = N3.frac (844534798937) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844534798937 : Int) * 1099511627776 = (844534798937 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P00LogValue.hi) = q11EdgeS000G030082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082P00.a.lo = N3.frac (849896015865) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (849896015865 : Int) * 549755813888 = (849896015865 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G030082P00AtanValue.lo = q11EdgeS000G030082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082P00.a.hi = N3.frac (424948007933) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (424948007933 : Int) * 274877906944 = (424948007933 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G030082P00AtanValue.hi = q11EdgeS000G030082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082P00_exact : edge (q11EdgeS000G030082X - pinnedEdge 0) q11EdgeS000G030082Y = q11EdgeS000G030082P00 := by
  rw [q11EdgeS000G030082P00U_exact]
  exact q11EdgeS000G030082P00AtU_exact

end Li2Lean.P0.Q11Data
end
