/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082E2U : Rat := ((496945723099139317849 : Rat) / 1255141045903107005000)
def q11EdgeS002G003082E2LogArgument : Rat := ((280655250232130755132849823997565049986801 : Rat) / 1575379045110745365820642712480070025000000)
def q11EdgeS002G003082E2AtanArgument : Rat := ((496945723099139317849 : Rat) / 183576138225000000000)
theorem q11EdgeS002G003082E2U_exact : q11EdgeS002G003082X - 2 = q11EdgeS002G003082E2U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 1 - (2 : Int) * 1255141045903107005000) * (1255141045903107005000 : Int) = (496945723099139317849 : Int) * 1255141045903107005000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082X - (2 : Rat)) = N3.frac (496945723099139317849) (1255141045903107005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082E2U = N3.frac (496945723099139317849) (1255141045903107005000) := rfl
  have hInt9 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (496945723099139317849 : Int) * 1255141045903107005000 = (496945723099139317849 : Int) * 1255141045903107005000 := rfl
  have hBridge12 : (q11EdgeS002G003082X - (2 : Rat)) = q11EdgeS002G003082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082E2LogArgument_exact : q11EdgeS002G003082E2U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082E2LogArgument := by
  have hBridge1 : q11EdgeS002G003082E2U = N3.frac (496945723099139317849) (1255141045903107005000) := rfl
  have hInt2 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (496945723099139317849 : Int) * (496945723099139317849 : Int) * (1575379045110745365820642712480070025000000 : Int) = (246955051706526448982224823997565049986801 : Int) * 1255141045903107005000 * 1255141045903107005000 := rfl
  have hBridge6 : (q11EdgeS002G003082E2U * q11EdgeS002G003082E2U) = N3.frac (246955051706526448982224823997565049986801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2U ^ 2) = (q11EdgeS002G003082E2U * q11EdgeS002G003082E2U) := pow_two q11EdgeS002G003082E2U
  have hBridge8 : (q11EdgeS002G003082E2U ^ 2) = N3.frac (246955051706526448982224823997565049986801) (1575379045110745365820642712480070025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((246955051706526448982224823997565049986801 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 1575379045110745365820642712480070025000000) * (1575379045110745365820642712480070025000000 : Int) = (280655250232130755132849823997565049986801 : Int) * 1575379045110745365820642712480070025000000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082E2U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (280655250232130755132849823997565049986801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082E2LogArgument = N3.frac (280655250232130755132849823997565049986801) (1575379045110745365820642712480070025000000) := rfl
  have hInt23 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (280655250232130755132849823997565049986801 : Int) * 1575379045110745365820642712480070025000000 = (280655250232130755132849823997565049986801 : Int) * 1575379045110745365820642712480070025000000 := rfl
  have hBridge26 : ((q11EdgeS002G003082E2U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082E2AtanArgument_exact : q11EdgeS002G003082E2U / q11EdgeS002G003082Y = q11EdgeS002G003082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G003082E2U = N3.frac (496945723099139317849) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (496945723099139317849 : Int) * 251028209180621401 * (183576138225000000000 : Int) = (496945723099139317849 : Int) * 1255141045903107005000 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082E2U / q11EdgeS002G003082Y) = N3.frac (496945723099139317849) (183576138225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082E2AtanArgument = N3.frac (496945723099139317849) (183576138225000000000) := rfl
  have hInt10 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (496945723099139317849 : Int) * 183576138225000000000 = (496945723099139317849 : Int) * 183576138225000000000 := rfl
  have hBridge13 : (q11EdgeS002G003082E2U / q11EdgeS002G003082Y) = q11EdgeS002G003082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082E2LogK : Int := -2
def q11EdgeS002G003082E2LogDown : Rat := ((783516099149 : Rat) / 1099511627776)
def q11EdgeS002G003082E2LogUp : Rat := ((391758049575 : Rat) / 549755813888)
def q11EdgeS002G003082E2LogY : Rat := ((-315995528627 : Rat) / 1883027726925)
theorem q11EdgeS002G003082E2LogK_exact : logRed q11EdgeS002G003082E2LogArgument = q11EdgeS002G003082E2LogK := by
  have hBridge1 : q11EdgeS002G003082E2LogArgument = N3.frac (280655250232130755132849823997565049986801) (1575379045110745365820642712480070025000000) := rfl
  have hInt2 : (1575379045110745365820642712480070025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-101673777330986407552269251298489957746799 : Int) * 280655250232130755132849823997565049986801 + (18113278520134163655396133617017346216106 : Int) * 1575379045110745365820642712480070025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082E2LogArgument.num = (280655250232130755132849823997565049986801 : Int) ∧ q11EdgeS002G003082E2LogArgument.den = (1575379045110745365820642712480070025000000 : Nat) := N3.canonical hInt2 (-101673777330986407552269251298489957746799) (18113278520134163655396133617017346216106) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 280655250232130755132849823997565049986801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (280655250232130755132849823997565049986801 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 280655250232130755132849823997565049986801 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1575379045110745365820642712480070025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1575379045110745365820642712480070025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1575379045110745365820642712480070025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196922380638843170727580339060008753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (280655250232130755132849823997565049986801 : Int) * 8 * (196922380638843170727580339060008753125000 : Int) = (280655250232130755132849823997565049986801 : Int) * 1575379045110745365820642712480070025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G003082E2LogArgument / pow2z (-3 : Int)) = N3.frac (280655250232130755132849823997565049986801) (196922380638843170727580339060008753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (196922380638843170727580339060008753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196922380638843170727580339060008753124999 rfl
  have hInt42 : (4 : Int) * 196922380638843170727580339060008753125000 < (280655250232130755132849823997565049986801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54276228141019582488228115752660137460402 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G003082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G003082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 280655250232130755132849823997565049986801 : Int) - (Nat.log2 1575379045110745365820642712480070025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G003082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G003082E2LogDown_exact : rdn (q11EdgeS002G003082E2LogArgument / pow2z q11EdgeS002G003082E2LogK) = q11EdgeS002G003082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G003082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G003082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G003082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G003082E2LogArgument = N3.frac (280655250232130755132849823997565049986801) (1575379045110745365820642712480070025000000) := rfl
  have hInt11 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (280655250232130755132849823997565049986801 : Int) * 4 * (393844761277686341455160678120017506250000 : Int) = (280655250232130755132849823997565049986801 : Int) * 1575379045110745365820642712480070025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082E2LogArgument / pow2z q11EdgeS002G003082E2LogK) = N3.frac (280655250232130755132849823997565049986801) (393844761277686341455160678120017506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (393844761277686341455160678120017506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (783516099149 : Int) * 393844761277686341455160678120017506250000 ≤ (280655250232130755132849823997565049986801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48761000087034297708144222843647643734576 rfl
  have hInt19 : (280655250232130755132849823997565049986801 : Int) * 1099511627776 < ((783516099149 : Int)+1) * 393844761277686341455160678120017506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345083761190652043747016455276369862515423 rfl
  have hBridge20 : (rdn (q11EdgeS002G003082E2LogArgument / pow2z q11EdgeS002G003082E2LogK)) = N3.frac (783516099149) 1099511627776 := root129_rdn_cert (783516099149 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G003082E2LogDown = N3.frac (783516099149) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (783516099149 : Int) * 1099511627776 = (783516099149 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G003082E2LogArgument / pow2z q11EdgeS002G003082E2LogK)) = q11EdgeS002G003082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G003082E2LogUp_exact : rup (q11EdgeS002G003082E2LogArgument / pow2z q11EdgeS002G003082E2LogK) = q11EdgeS002G003082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G003082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G003082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G003082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G003082E2LogArgument = N3.frac (280655250232130755132849823997565049986801) (1575379045110745365820642712480070025000000) := rfl
  have hInt18 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (280655250232130755132849823997565049986801 : Int) * 4 * (393844761277686341455160678120017506250000 : Int) = (280655250232130755132849823997565049986801 : Int) * 1575379045110745365820642712480070025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G003082E2LogArgument / pow2z q11EdgeS002G003082E2LogK) = N3.frac (280655250232130755132849823997565049986801) (393844761277686341455160678120017506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (393844761277686341455160678120017506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((783516099150 : Int)-1) * 393844761277686341455160678120017506250000 < (280655250232130755132849823997565049986801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48761000087034297708144222843647643734575 rfl
  have hInt26 : (280655250232130755132849823997565049986801 : Int) * 1099511627776 ≤ (783516099150 : Int) * 393844761277686341455160678120017506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345083761190652043747016455276369862515424 rfl
  have hBridge27 : (rup (q11EdgeS002G003082E2LogArgument / pow2z q11EdgeS002G003082E2LogK)) = N3.frac (783516099150) 1099511627776 := root129_rup_cert (783516099150 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G003082E2LogUp = N3.frac (391758049575) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (783516099150 : Int) * 549755813888 = (391758049575 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G003082E2LogArgument / pow2z q11EdgeS002G003082E2LogK)) = q11EdgeS002G003082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G003082E2LogY_exact : logCoordinate q11EdgeS002G003082E2LogDown = q11EdgeS002G003082E2LogY := by
  have hBridge1 : q11EdgeS002G003082E2LogDown = N3.frac (783516099149) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((783516099149 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-315995528627 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082E2LogDown - (1 : Rat)) = N3.frac (-315995528627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((783516099149 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1883027726925 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082E2LogDown + (1 : Rat)) = N3.frac (1883027726925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-315995528627 : Int) * 1099511627776 * (1883027726925 : Int) = (-315995528627 : Int) * 1099511627776 * (1883027726925 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082E2LogDown - (1 : Rat)) / (q11EdgeS002G003082E2LogDown + (1 : Rat))) = N3.frac (-315995528627) (1883027726925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082E2LogDown = ((q11EdgeS002G003082E2LogDown - (1 : Rat)) / (q11EdgeS002G003082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082E2LogDown = N3.frac (-315995528627) (1883027726925) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt23 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-315995528627 : Int) * 1883027726925 = (-315995528627 : Int) * 1883027726925 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082E2LogDown = q11EdgeS002G003082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082E2LogH0 : Rat := ((14523255246099926808563253407493872873287459121858708430462647966806321859257824267315679117257144951513732326827084072761556 : Rat) / 14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375)
def q11EdgeS002G003082E2LogH1 : Rat := ((1375710706227182139542506620723961964155210265883839894701718142260652372282628677582722785126508389 : Rat) / 4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375)
def q11EdgeS002G003082E2LogH2 : Rat := ((233550469203487859100522515013946108586809198710881588673150479416345030816 : Rat) / 1144220593444489849370420590572651594736328730751540088614605344470458984375)
def q11EdgeS002G003082E2LogH3 : Rat := ((47132708163076563665479243041770305681788377058829 : Rat) / 322698041818135506283247419464124603322221374609375)
def q11EdgeS002G003082E2LogH4 : Rat := ((1477866895965258172520668 : Rat) / 13001242541350552023170625)
def q11EdgeS002G003082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082E2LogP1 : Rat := ((99853174112257176505129 : Rat) / 3545793420368332369955625)
def q11EdgeS002G003082E2LogP2 : Rat := ((9970656380292746769232389535795686366563306641 : Rat) / 12572650979927357387658990368732127402164469140625)
def q11EdgeS002G003082E2LogP3 : Rat := ((995601687554859547240613131071632519025835998358165421396462336261689 : Rat) / 44580023121213890235211191840492919275441379120189873582387221213134765625)
def q11EdgeS002G003082E2LogP4 : Rat := ((99413988653872459284828325526348999227068103020210889061314075408663520654559227583794702881 : Rat) / 158071552663068339977527367279628812085397131967114775573620776657760319333296957910717926025390625)
def q11EdgeS002G003082E2LogP5 : Rat := ((9926802318249086122172530767142917159028996289183035057429720181398914770452426805231537985069739073354758527576649 : Rat) / 560489071380114066517592834756495886278280984768532667086081925066385264210617255613642543827506760641816201114654541015625)
def q11EdgeS002G003082E2LogP6 : Rat := ((991222720262084171869490373582597102447573800059820544598954571259332921543623259610578967296636437866752089274049197786214560559489132721 : Rat) / 1987378461487965043903187870167000469641757325349193563701008683472455845394887365368263780959357708672225911217616007063799997086584568023681640625)
theorem q11EdgeS002G003082E2LogH6_exact : hsum (q11EdgeS002G003082E2LogY ^ 2) 6 0 = q11EdgeS002G003082E2LogH6 := by
  have hBridge1 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt2 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge6 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge8 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082E2LogH5_exact : hsum (q11EdgeS002G003082E2LogY ^ 2) 5 1 = q11EdgeS002G003082E2LogH5 := by
  have hBridge1 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt2 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge6 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge8 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99853174112257176505129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3545793420368332369955625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH6)) = q11EdgeS002G003082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082E2LogY ^ 2) 5 0 q11EdgeS002G003082E2LogH6 q11EdgeS002G003082E2LogH5 q11EdgeS002G003082E2LogH6_exact hBridge32
theorem q11EdgeS002G003082E2LogH4_exact : hsum (q11EdgeS002G003082E2LogY ^ 2) 4 2 = q11EdgeS002G003082E2LogH4 := by
  have hBridge1 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt2 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge6 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge8 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E2LogH4 = N3.frac (1477866895965258172520668) (13001242541350552023170625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39003727624051656069511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99853174112257176505129 : Int) * (1 : Int) * (39003727624051656069511875 : Int) = (99853174112257176505129 : Int) * 3545793420368332369955625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH5) = N3.frac (99853174112257176505129) (39003727624051656069511875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39003727624051656069511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13001242541350552023170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39003727624051656069511875 + (99853174112257176505129 : Int) * 9) * (13001242541350552023170625 : Int) = (1477866895965258172520668 : Int) * 9 * 39003727624051656069511875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH5)) = N3.frac (1477866895965258172520668) (13001242541350552023170625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13001242541350552023170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13001242541350552023170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1477866895965258172520668 : Int) * 13001242541350552023170625 = (1477866895965258172520668 : Int) * 13001242541350552023170625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH5)) = q11EdgeS002G003082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082E2LogY ^ 2) 4 1 q11EdgeS002G003082E2LogH5 q11EdgeS002G003082E2LogH4 q11EdgeS002G003082E2LogH5_exact hBridge32
theorem q11EdgeS002G003082E2LogH3_exact : hsum (q11EdgeS002G003082E2LogY ^ 2) 3 3 = q11EdgeS002G003082E2LogH3 := by
  have hBridge1 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt2 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge6 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge8 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E2LogH3 = N3.frac (47132708163076563665479243041770305681788377058829) (322698041818135506283247419464124603322221374609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082E2LogH4 = N3.frac (1477866895965258172520668) (13001242541350552023170625) := rfl
  have hInt19 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13001242541350552023170625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46099720259733643754749631352017800474603053515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99853174112257176505129 : Int) * (1477866895965258172520668 : Int) * (46099720259733643754749631352017800474603053515625 : Int) = (147569700477559987247087384250357886740760506172 : Int) * 3545793420368332369955625 * 13001242541350552023170625 := rfl
  have hBridge23 : ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH4) = N3.frac (147569700477559987247087384250357886740760506172) (46099720259733643754749631352017800474603053515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46099720259733643754749631352017800474603053515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (322698041818135506283247419464124603322221374609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46099720259733643754749631352017800474603053515625 + (147569700477559987247087384250357886740760506172 : Int) * 7) * (322698041818135506283247419464124603322221374609375 : Int) = (47132708163076563665479243041770305681788377058829 : Int) * 7 * 46099720259733643754749631352017800474603053515625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH4)) = N3.frac (47132708163076563665479243041770305681788377058829) (322698041818135506283247419464124603322221374609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (322698041818135506283247419464124603322221374609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (322698041818135506283247419464124603322221374609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47132708163076563665479243041770305681788377058829 : Int) * 322698041818135506283247419464124603322221374609375 = (47132708163076563665479243041770305681788377058829 : Int) * 322698041818135506283247419464124603322221374609375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH4)) = q11EdgeS002G003082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082E2LogY ^ 2) 3 2 q11EdgeS002G003082E2LogH4 q11EdgeS002G003082E2LogH3 q11EdgeS002G003082E2LogH4_exact hBridge32
theorem q11EdgeS002G003082E2LogH2_exact : hsum (q11EdgeS002G003082E2LogY ^ 2) 2 4 = q11EdgeS002G003082E2LogH2 := by
  have hBridge1 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt2 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge6 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge8 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E2LogH2 = N3.frac (233550469203487859100522515013946108586809198710881588673150479416345030816) (1144220593444489849370420590572651594736328730751540088614605344470458984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082E2LogH3 = N3.frac (47132708163076563665479243041770305681788377058829) (322698041818135506283247419464124603322221374609375) := rfl
  have hInt19 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (322698041818135506283247419464124603322221374609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1144220593444489849370420590572651594736328730751540088614605344470458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99853174112257176505129 : Int) * (47132708163076563665479243041770305681788377058829 : Int) * (1144220593444489849370420590572651594736328730751540088614605344470458984375 : Int) = (4706350514589889226438396899415789639543452560573570950229410522253233941 : Int) * 3545793420368332369955625 * 322698041818135506283247419464124603322221374609375 := rfl
  have hBridge23 : ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH3) = N3.frac (4706350514589889226438396899415789639543452560573570950229410522253233941) (1144220593444489849370420590572651594736328730751540088614605344470458984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1144220593444489849370420590572651594736328730751540088614605344470458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1144220593444489849370420590572651594736328730751540088614605344470458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1144220593444489849370420590572651594736328730751540088614605344470458984375 + (4706350514589889226438396899415789639543452560573570950229410522253233941 : Int) * 5) * (1144220593444489849370420590572651594736328730751540088614605344470458984375 : Int) = (233550469203487859100522515013946108586809198710881588673150479416345030816 : Int) * 5 * 1144220593444489849370420590572651594736328730751540088614605344470458984375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH3)) = N3.frac (233550469203487859100522515013946108586809198710881588673150479416345030816) (1144220593444489849370420590572651594736328730751540088614605344470458984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1144220593444489849370420590572651594736328730751540088614605344470458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1144220593444489849370420590572651594736328730751540088614605344470458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233550469203487859100522515013946108586809198710881588673150479416345030816 : Int) * 1144220593444489849370420590572651594736328730751540088614605344470458984375 = (233550469203487859100522515013946108586809198710881588673150479416345030816 : Int) * 1144220593444489849370420590572651594736328730751540088614605344470458984375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH3)) = q11EdgeS002G003082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082E2LogY ^ 2) 2 3 q11EdgeS002G003082E2LogH3 q11EdgeS002G003082E2LogH2 q11EdgeS002G003082E2LogH3_exact hBridge32
theorem q11EdgeS002G003082E2LogH1_exact : hsum (q11EdgeS002G003082E2LogY ^ 2) 1 5 = q11EdgeS002G003082E2LogH1 := by
  have hBridge1 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt2 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge6 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge8 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E2LogH1 = N3.frac (1375710706227182139542506620723961964155210265883839894701718142260652372282628677582722785126508389) (4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082E2LogH2 = N3.frac (233550469203487859100522515013946108586809198710881588673150479416345030816) (1144220593444489849370420590572651594736328730751540088614605344470458984375) := rfl
  have hInt19 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1144220593444489849370420590572651594736328730751540088614605344470458984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99853174112257176505129 : Int) * (233550469203487859100522515013946108586809198710881588673150479416345030816 : Int) * (4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 : Int) = (23320755665375230845883589553804349646812581276302370349629275299814084653310259902136084687055264 : Int) * 3545793420368332369955625 * 1144220593444489849370420590572651594736328730751540088614605344470458984375 := rfl
  have hBridge23 : ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH2) = N3.frac (23320755665375230845883589553804349646812581276302370349629275299814084653310259902136084687055264) (4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 + (23320755665375230845883589553804349646812581276302370349629275299814084653310259902136084687055264 : Int) * 3) * (4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 : Int) = (1375710706227182139542506620723961964155210265883839894701718142260652372282628677582722785126508389 : Int) * 3 * 4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH2)) = N3.frac (1375710706227182139542506620723961964155210265883839894701718142260652372282628677582722785126508389) (4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1375710706227182139542506620723961964155210265883839894701718142260652372282628677582722785126508389 : Int) * 4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 = (1375710706227182139542506620723961964155210265883839894701718142260652372282628677582722785126508389 : Int) * 4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH2)) = q11EdgeS002G003082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082E2LogY ^ 2) 1 4 q11EdgeS002G003082E2LogH2 q11EdgeS002G003082E2LogH1 q11EdgeS002G003082E2LogH2_exact hBridge32
theorem q11EdgeS002G003082E2LogH0_exact : hsum (q11EdgeS002G003082E2LogY ^ 2) 0 6 = q11EdgeS002G003082E2LogH0 := by
  have hBridge1 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt2 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge6 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge8 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E2LogH0 = N3.frac (14523255246099926808563253407493872873287459121858708430462647966806321859257824267315679117257144951513732326827084072761556) (14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082E2LogH1 = N3.frac (1375710706227182139542506620723961964155210265883839894701718142260652372282628677582722785126508389) (4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375) := rfl
  have hInt19 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99853174112257176505129 : Int) * (1375710706227182139542506620723961964155210265883839894701718142260652372282628677582722785126508389 : Int) * (14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 : Int) = (137369080676999101278370648743811792144913846133036641919878556769100077851981373232187159017804761707116498217617520027181 : Int) * 3545793420368332369955625 * 4057169851685420726089869093510472843525193053822612573056266600882514862887955253041760101318359375 := rfl
  have hBridge23 : ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH1) = N3.frac (137369080676999101278370648743811792144913846133036641919878556769100077851981373232187159017804761707116498217617520027181) (14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 + (137369080676999101278370648743811792144913846133036641919878556769100077851981373232187159017804761707116498217617520027181 : Int) * 1) * (14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 : Int) = (14523255246099926808563253407493872873287459121858708430462647966806321859257824267315679117257144951513732326827084072761556 : Int) * 1 * 14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH1)) = N3.frac (14523255246099926808563253407493872873287459121858708430462647966806321859257824267315679117257144951513732326827084072761556) (14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14523255246099926808563253407493872873287459121858708430462647966806321859257824267315679117257144951513732326827084072761556 : Int) * 14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 = (14523255246099926808563253407493872873287459121858708430462647966806321859257824267315679117257144951513732326827084072761556 : Int) * 14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082E2LogY ^ 2) * q11EdgeS002G003082E2LogH1)) = q11EdgeS002G003082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082E2LogY ^ 2) 0 5 q11EdgeS002G003082E2LogH1 q11EdgeS002G003082E2LogH0 q11EdgeS002G003082E2LogH1_exact hBridge32
theorem q11EdgeS002G003082E2LogP0_exact : (q11EdgeS002G003082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082E2LogP0 := by
  have hBridge1 : q11EdgeS002G003082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082E2LogP1_exact : (q11EdgeS002G003082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082E2LogP1 := by
  have hBridge1 : q11EdgeS002G003082E2LogP1 = N3.frac (99853174112257176505129) (3545793420368332369955625) := rfl
  have hBridge2 : q11EdgeS002G003082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt4 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge8 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge10 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (99853174112257176505129 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1 * 3545793420368332369955625 := rfl
  have hBridge15 : (q11EdgeS002G003082E2LogP0 * (q11EdgeS002G003082E2LogY ^ 2)) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99853174112257176505129 : Int) * 3545793420368332369955625 = (99853174112257176505129 : Int) * 3545793420368332369955625 := rfl
  have hBridge19 : (q11EdgeS002G003082E2LogP0 * (q11EdgeS002G003082E2LogY ^ 2)) = q11EdgeS002G003082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E2LogY ^ 2) 0 q11EdgeS002G003082E2LogP0 q11EdgeS002G003082E2LogP1 q11EdgeS002G003082E2LogP0_exact hBridge19
theorem q11EdgeS002G003082E2LogP2_exact : (q11EdgeS002G003082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082E2LogP2 := by
  have hBridge1 : q11EdgeS002G003082E2LogP2 = N3.frac (9970656380292746769232389535795686366563306641) (12572650979927357387658990368732127402164469140625) := rfl
  have hBridge2 : q11EdgeS002G003082E2LogP1 = N3.frac (99853174112257176505129) (3545793420368332369955625) := rfl
  have hBridge3 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt4 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge8 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge10 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge9.trans hBridge8
  have hInt11 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12572650979927357387658990368732127402164469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99853174112257176505129 : Int) * (99853174112257176505129 : Int) * (12572650979927357387658990368732127402164469140625 : Int) = (9970656380292746769232389535795686366563306641 : Int) * 3545793420368332369955625 * 3545793420368332369955625 := rfl
  have hBridge15 : (q11EdgeS002G003082E2LogP1 * (q11EdgeS002G003082E2LogY ^ 2)) = N3.frac (9970656380292746769232389535795686366563306641) (12572650979927357387658990368732127402164469140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12572650979927357387658990368732127402164469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12572650979927357387658990368732127402164469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9970656380292746769232389535795686366563306641 : Int) * 12572650979927357387658990368732127402164469140625 = (9970656380292746769232389535795686366563306641 : Int) * 12572650979927357387658990368732127402164469140625 := rfl
  have hBridge19 : (q11EdgeS002G003082E2LogP1 * (q11EdgeS002G003082E2LogY ^ 2)) = q11EdgeS002G003082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E2LogY ^ 2) 1 q11EdgeS002G003082E2LogP1 q11EdgeS002G003082E2LogP2 q11EdgeS002G003082E2LogP1_exact hBridge19
theorem q11EdgeS002G003082E2LogP3_exact : (q11EdgeS002G003082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082E2LogP3 := by
  have hBridge1 : q11EdgeS002G003082E2LogP3 = N3.frac (995601687554859547240613131071632519025835998358165421396462336261689) (44580023121213890235211191840492919275441379120189873582387221213134765625) := rfl
  have hBridge2 : q11EdgeS002G003082E2LogP2 = N3.frac (9970656380292746769232389535795686366563306641) (12572650979927357387658990368732127402164469140625) := rfl
  have hBridge3 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt4 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge8 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge10 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge9.trans hBridge8
  have hInt11 : (12572650979927357387658990368732127402164469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44580023121213890235211191840492919275441379120189873582387221213134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9970656380292746769232389535795686366563306641 : Int) * (99853174112257176505129 : Int) * (44580023121213890235211191840492919275441379120189873582387221213134765625 : Int) = (995601687554859547240613131071632519025835998358165421396462336261689 : Int) * 12572650979927357387658990368732127402164469140625 * 3545793420368332369955625 := rfl
  have hBridge15 : (q11EdgeS002G003082E2LogP2 * (q11EdgeS002G003082E2LogY ^ 2)) = N3.frac (995601687554859547240613131071632519025835998358165421396462336261689) (44580023121213890235211191840492919275441379120189873582387221213134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44580023121213890235211191840492919275441379120189873582387221213134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44580023121213890235211191840492919275441379120189873582387221213134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (995601687554859547240613131071632519025835998358165421396462336261689 : Int) * 44580023121213890235211191840492919275441379120189873582387221213134765625 = (995601687554859547240613131071632519025835998358165421396462336261689 : Int) * 44580023121213890235211191840492919275441379120189873582387221213134765625 := rfl
  have hBridge19 : (q11EdgeS002G003082E2LogP2 * (q11EdgeS002G003082E2LogY ^ 2)) = q11EdgeS002G003082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E2LogY ^ 2) 2 q11EdgeS002G003082E2LogP2 q11EdgeS002G003082E2LogP3 q11EdgeS002G003082E2LogP2_exact hBridge19
theorem q11EdgeS002G003082E2LogP4_exact : (q11EdgeS002G003082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082E2LogP4 := by
  have hBridge1 : q11EdgeS002G003082E2LogP4 = N3.frac (99413988653872459284828325526348999227068103020210889061314075408663520654559227583794702881) (158071552663068339977527367279628812085397131967114775573620776657760319333296957910717926025390625) := rfl
  have hBridge2 : q11EdgeS002G003082E2LogP3 = N3.frac (995601687554859547240613131071632519025835998358165421396462336261689) (44580023121213890235211191840492919275441379120189873582387221213134765625) := rfl
  have hBridge3 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt4 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge8 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge10 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge9.trans hBridge8
  have hInt11 : (44580023121213890235211191840492919275441379120189873582387221213134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (158071552663068339977527367279628812085397131967114775573620776657760319333296957910717926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (995601687554859547240613131071632519025835998358165421396462336261689 : Int) * (99853174112257176505129 : Int) * (158071552663068339977527367279628812085397131967114775573620776657760319333296957910717926025390625 : Int) = (99413988653872459284828325526348999227068103020210889061314075408663520654559227583794702881 : Int) * 44580023121213890235211191840492919275441379120189873582387221213134765625 * 3545793420368332369955625 := rfl
  have hBridge15 : (q11EdgeS002G003082E2LogP3 * (q11EdgeS002G003082E2LogY ^ 2)) = N3.frac (99413988653872459284828325526348999227068103020210889061314075408663520654559227583794702881) (158071552663068339977527367279628812085397131967114775573620776657760319333296957910717926025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158071552663068339977527367279628812085397131967114775573620776657760319333296957910717926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (158071552663068339977527367279628812085397131967114775573620776657760319333296957910717926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99413988653872459284828325526348999227068103020210889061314075408663520654559227583794702881 : Int) * 158071552663068339977527367279628812085397131967114775573620776657760319333296957910717926025390625 = (99413988653872459284828325526348999227068103020210889061314075408663520654559227583794702881 : Int) * 158071552663068339977527367279628812085397131967114775573620776657760319333296957910717926025390625 := rfl
  have hBridge19 : (q11EdgeS002G003082E2LogP3 * (q11EdgeS002G003082E2LogY ^ 2)) = q11EdgeS002G003082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E2LogY ^ 2) 3 q11EdgeS002G003082E2LogP3 q11EdgeS002G003082E2LogP4 q11EdgeS002G003082E2LogP3_exact hBridge19
theorem q11EdgeS002G003082E2LogP5_exact : (q11EdgeS002G003082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082E2LogP5 := by
  have hBridge1 : q11EdgeS002G003082E2LogP5 = N3.frac (9926802318249086122172530767142917159028996289183035057429720181398914770452426805231537985069739073354758527576649) (560489071380114066517592834756495886278280984768532667086081925066385264210617255613642543827506760641816201114654541015625) := rfl
  have hBridge2 : q11EdgeS002G003082E2LogP4 = N3.frac (99413988653872459284828325526348999227068103020210889061314075408663520654559227583794702881) (158071552663068339977527367279628812085397131967114775573620776657760319333296957910717926025390625) := rfl
  have hBridge3 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt4 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge8 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge10 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge9.trans hBridge8
  have hInt11 : (158071552663068339977527367279628812085397131967114775573620776657760319333296957910717926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (560489071380114066517592834756495886278280984768532667086081925066385264210617255613642543827506760641816201114654541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99413988653872459284828325526348999227068103020210889061314075408663520654559227583794702881 : Int) * (99853174112257176505129 : Int) * (560489071380114066517592834756495886278280984768532667086081925066385264210617255613642543827506760641816201114654541015625 : Int) = (9926802318249086122172530767142917159028996289183035057429720181398914770452426805231537985069739073354758527576649 : Int) * 158071552663068339977527367279628812085397131967114775573620776657760319333296957910717926025390625 * 3545793420368332369955625 := rfl
  have hBridge15 : (q11EdgeS002G003082E2LogP4 * (q11EdgeS002G003082E2LogY ^ 2)) = N3.frac (9926802318249086122172530767142917159028996289183035057429720181398914770452426805231537985069739073354758527576649) (560489071380114066517592834756495886278280984768532667086081925066385264210617255613642543827506760641816201114654541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (560489071380114066517592834756495886278280984768532667086081925066385264210617255613642543827506760641816201114654541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (560489071380114066517592834756495886278280984768532667086081925066385264210617255613642543827506760641816201114654541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9926802318249086122172530767142917159028996289183035057429720181398914770452426805231537985069739073354758527576649 : Int) * 560489071380114066517592834756495886278280984768532667086081925066385264210617255613642543827506760641816201114654541015625 = (9926802318249086122172530767142917159028996289183035057429720181398914770452426805231537985069739073354758527576649 : Int) * 560489071380114066517592834756495886278280984768532667086081925066385264210617255613642543827506760641816201114654541015625 := rfl
  have hBridge19 : (q11EdgeS002G003082E2LogP4 * (q11EdgeS002G003082E2LogY ^ 2)) = q11EdgeS002G003082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E2LogY ^ 2) 4 q11EdgeS002G003082E2LogP4 q11EdgeS002G003082E2LogP5 q11EdgeS002G003082E2LogP4_exact hBridge19
theorem q11EdgeS002G003082E2LogP6_exact : (q11EdgeS002G003082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082E2LogP6 := by
  have hBridge1 : q11EdgeS002G003082E2LogP6 = N3.frac (991222720262084171869490373582597102447573800059820544598954571259332921543623259610578967296636437866752089274049197786214560559489132721) (1987378461487965043903187870167000469641757325349193563701008683472455845394887365368263780959357708672225911217616007063799997086584568023681640625) := rfl
  have hBridge2 : q11EdgeS002G003082E2LogP5 = N3.frac (9926802318249086122172530767142917159028996289183035057429720181398914770452426805231537985069739073354758527576649) (560489071380114066517592834756495886278280984768532667086081925066385264210617255613642543827506760641816201114654541015625) := rfl
  have hBridge3 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hInt4 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge8 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge10 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge9.trans hBridge8
  have hInt11 : (560489071380114066517592834756495886278280984768532667086081925066385264210617255613642543827506760641816201114654541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1987378461487965043903187870167000469641757325349193563701008683472455845394887365368263780959357708672225911217616007063799997086584568023681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9926802318249086122172530767142917159028996289183035057429720181398914770452426805231537985069739073354758527576649 : Int) * (99853174112257176505129 : Int) * (1987378461487965043903187870167000469641757325349193563701008683472455845394887365368263780959357708672225911217616007063799997086584568023681640625 : Int) = (991222720262084171869490373582597102447573800059820544598954571259332921543623259610578967296636437866752089274049197786214560559489132721 : Int) * 560489071380114066517592834756495886278280984768532667086081925066385264210617255613642543827506760641816201114654541015625 * 3545793420368332369955625 := rfl
  have hBridge15 : (q11EdgeS002G003082E2LogP5 * (q11EdgeS002G003082E2LogY ^ 2)) = N3.frac (991222720262084171869490373582597102447573800059820544598954571259332921543623259610578967296636437866752089274049197786214560559489132721) (1987378461487965043903187870167000469641757325349193563701008683472455845394887365368263780959357708672225911217616007063799997086584568023681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1987378461487965043903187870167000469641757325349193563701008683472455845394887365368263780959357708672225911217616007063799997086584568023681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1987378461487965043903187870167000469641757325349193563701008683472455845394887365368263780959357708672225911217616007063799997086584568023681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (991222720262084171869490373582597102447573800059820544598954571259332921543623259610578967296636437866752089274049197786214560559489132721 : Int) * 1987378461487965043903187870167000469641757325349193563701008683472455845394887365368263780959357708672225911217616007063799997086584568023681640625 = (991222720262084171869490373582597102447573800059820544598954571259332921543623259610578967296636437866752089274049197786214560559489132721 : Int) * 1987378461487965043903187870167000469641757325349193563701008683472455845394887365368263780959357708672225911217616007063799997086584568023681640625 := rfl
  have hBridge19 : (q11EdgeS002G003082E2LogP5 * (q11EdgeS002G003082E2LogY ^ 2)) = q11EdgeS002G003082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E2LogY ^ 2) 5 q11EdgeS002G003082E2LogP5 q11EdgeS002G003082E2LogP6 q11EdgeS002G003082E2LogP5_exact hBridge19
def q11EdgeS002G003082E2LogPositive : QI := ⟨((-948397024221 : Rat) / 549755813888), ((-1896794048061 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082E2LogPositive_exact : logPos q11EdgeS002G003082E2LogArgument q11EdgeS002G003082E2LogK = q11EdgeS002G003082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082E2LogArgument q11EdgeS002G003082E2LogK q11EdgeS002G003082E2LogDown q11EdgeS002G003082E2LogUp q11EdgeS002G003082E2LogY q11EdgeS002G003082E2LogH0 q11EdgeS002G003082E2LogP6 q11EdgeS002G003082E2LogPositive
    q11EdgeS002G003082E2LogDown_exact q11EdgeS002G003082E2LogUp_exact q11EdgeS002G003082E2LogY_exact q11EdgeS002G003082E2LogH0_exact q11EdgeS002G003082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E2LogDown = N3.frac (783516099149) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082E2LogUp = N3.frac (391758049575) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G003082E2LogY = N3.frac (-315995528627) (1883027726925) := rfl
  have hBridge7 : q11EdgeS002G003082E2LogH0 = N3.frac (14523255246099926808563253407493872873287459121858708430462647966806321859257824267315679117257144951513732326827084072761556) (14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375) := rfl
  have hBridge8 : q11EdgeS002G003082E2LogP6 = N3.frac (991222720262084171869490373582597102447573800059820544598954571259332921543623259610578967296636437866752089274049197786214560559489132721) (1987378461487965043903187870167000469641757325349193563701008683472455845394887365368263780959357708672225911217616007063799997086584568023681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (783516099149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783516099148 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1883027726925 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1883027726924 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-315995528627 : Int) * 1 < (0 : Int) * 1883027726925 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315995528626 rfl
  have hBridge16 : q11EdgeS002G003082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G003082E2LogY) = N3.frac (315995528627) (1883027726925) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-315995528627) (1883027726925))
  have hInt18 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-315995528627 : Int) * (14523255246099926808563253407493872873287459121858708430462647966806321859257824267315679117257144951513732326827084072761556 : Int) * (27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875 : Int) = (-4589283718876197351937954290867985401858006032541395781287505914449170424841681673236286980943176237246346130465503165193260019943063612 : Int) * 1883027726925 * 14385886165422927707284882758750061081142545275725671788542769410037221781405842894083491958239340189806615828609466552734375 := rfl
  have hBridge22 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogH0) = N3.frac (-4589283718876197351937954290867985401858006032541395781287505914449170424841681673236286980943176237246346130465503165193260019943063612) (27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4589283718876197351937954290867985401858006032541395781287505914449170424841681673236286980943176237246346130465503165193260019943063612 : Int) * (27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875 : Int) = (-9178567437752394703875908581735970803716012065082791562575011828898340849683363346472573961886352474492692260931006330386520039886127224 : Int) * 1 * 27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogH0)) = N3.frac (-9178567437752394703875908581735970803716012065082791562575011828898340849683363346472573961886352474492692260931006330386520039886127224) (27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1987378461487965043903187870167000469641757325349193563701008683472455845394887365368263780959357708672225911217616007063799997086584568023681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3742288746875386469864877684921798914494925765414759638137750571568825346401363984625803712993705441969037917480194328798842051966772961537416279315948486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (315995528627 : Int) * (991222720262084171869490373582597102447573800059820544598954571259332921543623259610578967296636437866752089274049197786214560559489132721 : Int) * (3742288746875386469864877684921798914494925765414759638137750571568825346401363984625803712993705441969037917480194328798842051966772961537416279315948486328125 : Int) = (313221947476310231874669133453320487235479558503498197213301679456651047650561548761577758932428376302734566637709872927260148197240273375234157904067 : Int) * 1883027726925 * 1987378461487965043903187870167000469641757325349193563701008683472455845394887365368263780959357708672225911217616007063799997086584568023681640625 := rfl
  have hBridge32 : ((-q11EdgeS002G003082E2LogY) * q11EdgeS002G003082E2LogP6) = N3.frac (313221947476310231874669133453320487235479558503498197213301679456651047650561548761577758932428376302734566637709872927260148197240273375234157904067) (3742288746875386469864877684921798914494925765414759638137750571568825346401363984625803712993705441969037917480194328798842051966772961537416279315948486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1883027726925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-315995528627 : Int) * (-315995528627 : Int) * (3545793420368332369955625 : Int) = (99853174112257176505129 : Int) * 1883027726925 * 1883027726925 := rfl
  have hBridge37 : (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) = N3.frac (99853174112257176505129) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G003082E2LogY ^ 2) = (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogY) := pow_two q11EdgeS002G003082E2LogY
  have hBridge39 : (q11EdgeS002G003082E2LogY ^ 2) = N3.frac (99853174112257176505129) (3545793420368332369955625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3545793420368332369955625 - (99853174112257176505129 : Int) * 1) * (3545793420368332369955625 : Int) = (3445940246256075193450496 : Int) * 1 * 3545793420368332369955625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G003082E2LogY ^ 2)) = N3.frac (3445940246256075193450496) (3545793420368332369955625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3742288746875386469864877684921798914494925765414759638137750571568825346401363984625803712993705441969037917480194328798842051966772961537416279315948486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3545793420368332369955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3636902063129644913692104726621288950102917709770493265048958660560119530430121886572064972717121830203814751265973686610814145627181547520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3445940246256075193450496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (313221947476310231874669133453320487235479558503498197213301679456651047650561548761577758932428376302734566637709872927260148197240273375234157904067 : Int) * 3545793420368332369955625 * (3636902063129644913692104726621288950102917709770493265048958660560119530430121886572064972717121830203814751265973686610814145627181547520000000000000000000000 : Int) = (313221947476310231874669133453320487235479558503498197213301679456651047650561548761577758932428376302734566637709872927260148197240273375234157904067 : Int) * 3742288746875386469864877684921798914494925765414759638137750571568825346401363984625803712993705441969037917480194328798842051966772961537416279315948486328125 * (3445940246256075193450496 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G003082E2LogY) * q11EdgeS002G003082E2LogP6) / ((1 : Rat) - (q11EdgeS002G003082E2LogY ^ 2))) = N3.frac (313221947476310231874669133453320487235479558503498197213301679456651047650561548761577758932428376302734566637709872927260148197240273375234157904067) (3636902063129644913692104726621288950102917709770493265048958660560119530430121886572064972717121830203814751265973686610814145627181547520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3636902063129644913692104726621288950102917709770493265048958660560119530430121886572064972717121830203814751265973686610814145627181547520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1818451031564822456846052363310644475051458854885246632524479330280059765215060943286032486358560915101907375632986843305407072813590773760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (313221947476310231874669133453320487235479558503498197213301679456651047650561548761577758932428376302734566637709872927260148197240273375234157904067 : Int) * (1818451031564822456846052363310644475051458854885246632524479330280059765215060943286032486358560915101907375632986843305407072813590773760000000000000000000000 : Int) = (313221947476310231874669133453320487235479558503498197213301679456651047650561548761577758932428376302734566637709872927260148197240273375234157904067 : Int) * 1 * 3636902063129644913692104726621288950102917709770493265048958660560119530430121886572064972717121830203814751265973686610814145627181547520000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G003082E2LogY) * q11EdgeS002G003082E2LogP6) / ((1 : Rat) - (q11EdgeS002G003082E2LogY ^ 2)))) = N3.frac (313221947476310231874669133453320487235479558503498197213301679456651047650561548761577758932428376302734566637709872927260148197240273375234157904067) (1818451031564822456846052363310644475051458854885246632524479330280059765215060943286032486358560915101907375632986843305407072813590773760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G003082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G003082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G003082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G003082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((391758049575 : Int) * 1099511627776 - (783516099149 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G003082E2LogUp - q11EdgeS002G003082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (783516099149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (783516099149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (783516099149 : Int) = (1 : Int) * 1099511627776 * (783516099149 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G003082E2LogUp - q11EdgeS002G003082E2LogDown) / q11EdgeS002G003082E2LogDown) = N3.frac (1) (783516099149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1818451031564822456846052363310644475051458854885246632524479330280059765215060943286032486358560915101907375632986843305407072813590773760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (571513181348944200723045028469059692159029925821077513079122075230875926210447725032753067141262001889170889484653007895985080027128528896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9178567437752394703875908581735970803716012065082791562575011828898340849683363346472573961886352474492692260931006330386520039886127224 : Int) * 1818451031564822456846052363310644475051458854885246632524479330280059765215060943286032486358560915101907375632986843305407072813590773760000000000000000000000 - (313221947476310231874669133453320487235479558503498197213301679456651047650561548761577758932428376302734566637709872927260148197240273375234157904067 : Int) * 27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875) * (571513181348944200723045028469059692159029925821077513079122075230875926210447725032753067141262001889170889484653007895985080027128528896000000000000000000000 : Int) = (-193645683384521674054906359291624582438645512156040719881428292410488059923432918557022953903017696300959455378863023812563444796613121493931864873830092495787 : Int) * 27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875 * 1818451031564822456846052363310644475051458854885246632524479330280059765215060943286032486358560915101907375632986843305407072813590773760000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082E2LogY) * q11EdgeS002G003082E2LogP6) / ((1 : Rat) - (q11EdgeS002G003082E2LogY ^ 2))))) = N3.frac (-193645683384521674054906359291624582438645512156040719881428292410488059923432918557022953903017696300959455378863023812563444796613121493931864873830092495787) (571513181348944200723045028469059692159029925821077513079122075230875926210447725032753067141262001889170889484653007895985080027128528896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G003082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (571513181348944200723045028469059692159029925821077513079122075230875926210447725032753067141262001889170889484653007895985080027128528896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (571513181348944200723045028469059692159029925821077513079122075230875926210447725032753067141262001889170889484653007895985080027128528896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-193645683384521674054906359291624582438645512156040719881428292410488059923432918557022953903017696300959455378863023812563444796613121493931864873830092495787 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 571513181348944200723045028469059692159029925821077513079122075230875926210447725032753067141262001889170889484653007895985080027128528896000000000000000000000) * (571513181348944200723045028469059692159029925821077513079122075230875926210447725032753067141262001889170889484653007895985080027128528896000000000000000000000 : Int) = (-985931183994252461805771818487285763760553417724018525939051130589048958950646961422912321309208733531831365273296583727727650019733573688957643327281840380843 : Int) * 571513181348944200723045028469059692159029925821077513079122075230875926210447725032753067141262001889170889484653007895985080027128528896000000000000000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082E2LogY) * q11EdgeS002G003082E2LogP6) / ((1 : Rat) - (q11EdgeS002G003082E2LogY ^ 2))))) + ((q11EdgeS002G003082E2LogK : Rat) * L2.hi)) = N3.frac (-985931183994252461805771818487285763760553417724018525939051130589048958950646961422912321309208733531831365273296583727727650019733573688957643327281840380843) (571513181348944200723045028469059692159029925821077513079122075230875926210447725032753067141262001889170889484653007895985080027128528896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1818451031564822456846052363310644475051458854885246632524479330280059765215060943286032486358560915101907375632986843305407072813590773760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9178567437752394703875908581735970803716012065082791562575011828898340849683363346472573961886352474492692260931006330386520039886127224 : Int) * 1818451031564822456846052363310644475051458854885246632524479330280059765215060943286032486358560915101907375632986843305407072813590773760000000000000000000000 + (313221947476310231874669133453320487235479558503498197213301679456651047650561548761577758932428376302734566637709872927260148197240273375234157904067 : Int) * 27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875) * (20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 : Int) = (-6777598911567375747442897473964139449379542206280874908773029895674445149273829101183449313850908674020156659600045367410103363481735991948329256328901763463071 : Int) * 27089022525878140091927254544624250671828755012458609127848290340326813010682743575759701393289941782723349859073209186332225799560546875 * 1818451031564822456846052363310644475051458854885246632524479330280059765215060943286032486358560915101907375632986843305407072813590773760000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082E2LogY) * q11EdgeS002G003082E2LogP6) / ((1 : Rat) - (q11EdgeS002G003082E2LogY ^ 2))))) = N3.frac (-6777598911567375747442897473964139449379542206280874908773029895674445149273829101183449313850908674020156659600045367410103363481735991948329256328901763463071) (20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (783516099149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6777598911567375747442897473964139449379542206280874908773029895674445149273829101183449313850908674020156659600045367410103363481735991948329256328901763463071 : Int) * 783516099149 + (1 : Int) * 20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000) * (20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 : Int) = (-6777598911541846008655221184053033476304109203292474883621196851832743373212853623021282892137111111687505300411373573937674971108693447308329256328901763463071 : Int) * 20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 * 783516099149 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082E2LogY) * q11EdgeS002G003082E2LogP6) / ((1 : Rat) - (q11EdgeS002G003082E2LogY ^ 2))))) + ((q11EdgeS002G003082E2LogUp - q11EdgeS002G003082E2LogDown) / q11EdgeS002G003082E2LogDown)) = N3.frac (-6777598911541846008655221184053033476304109203292474883621196851832743373212853623021282892137111111687505300411373573937674971108693447308329256328901763463071) (20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G003082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6777598911541846008655221184053033476304109203292474883621196851832743373212853623021282892137111111687505300411373573937674971108693447308329256328901763463071 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000) * (20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 : Int) = (-34507591432882423579895506333206748728520272746178863917186864093274899413249806578061249436519066074015729432016659830836180191653983563581512546597813942417311 : Int) * 20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082E2LogY) * q11EdgeS002G003082E2LogP6) / ((1 : Rat) - (q11EdgeS002G003082E2LogY ^ 2))))) + ((q11EdgeS002G003082E2LogUp - q11EdgeS002G003082E2LogDown) / q11EdgeS002G003082E2LogDown)) + ((q11EdgeS002G003082E2LogK : Rat) * L2.lo)) = N3.frac (-34507591432882423579895506333206748728520272746178863917186864093274899413249806578061249436519066074015729432016659830836180191653983563581512546597813942417311) (20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (571513181348944200723045028469059692159029925821077513079122075230875926210447725032753067141262001889170889484653007895985080027128528896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1896794048442 : Int) * 571513181348944200723045028469059692159029925821077513079122075230875926210447725032753067141262001889170889484653007895985080027128528896000000000000000000000 ≤ (-985931183994252461805771818487285763760553417724018525939051130589048958950646961422912321309208733531831365273296583727727650019733573688957643327281840380843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191315463463002658705698754847137265256868380810978585447273338927554239869913726552170044242565722394379994524429923485977384336157248535518973334305302904832 rfl
  have hInt115 : (-985931183994252461805771818487285763760553417724018525939051130589048958950646961422912321309208733531831365273296583727727650019733573688957643327281840380843 : Int) * 1099511627776 < ((-1896794048442 : Int)+1) * 571513181348944200723045028469059692159029925821077513079122075230875926210447725032753067141262001889170889484653007895985080027128528896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380197717885941542017346273621922426902161545010098927631848736303321686340533998480583022898696279494790894960223084410007695690971280360481026665694697095167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082E2LogY) * q11EdgeS002G003082E2LogP6) / ((1 : Rat) - (q11EdgeS002G003082E2LogY ^ 2))))) + ((q11EdgeS002G003082E2LogK : Rat) * L2.hi))) = N3.frac (-1896794048442) 1099511627776 := root129_rdn_cert (-1896794048442 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1896794048061 : Int)-1) * 20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 < (-34507591432882423579895506333206748728520272746178863917186864093274899413249806578061249436519066074015729432016659830836180191653983563581512546597813942417311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10246787121994284420742543872524275314029480828449289136802847932294036119726583400787951114249638302317694512588346643906030843119240414390541369554450109169663 rfl
  have hInt119 : (-34507591432882423579895506333206748728520272746178863917186864093274899413249806578061249436519066074015729432016659830836180191653983563581512546597813942417311 : Int) * 1099511627776 ≤ (-1896794048061 : Int) * 20002961347213047025306575996417089225566047403737712957769272633080657417365670376146357349944170066120981131962855276359477800949498511360000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9756174225218762604564032123892813911536566575288423820966424700786621297639086975358406235694531763803286619374508632453446957830258096969458630445549890830336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082E2LogY) * q11EdgeS002G003082E2LogP6) / ((1 : Rat) - (q11EdgeS002G003082E2LogY ^ 2))))) + ((q11EdgeS002G003082E2LogUp - q11EdgeS002G003082E2LogDown) / q11EdgeS002G003082E2LogDown)) + ((q11EdgeS002G003082E2LogK : Rat) * L2.lo))) = N3.frac (-1896794048061) 1099511627776 := root129_rup_cert (-1896794048061 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G003082E2LogPositive.lo = N3.frac (-948397024221) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G003082E2LogPositive.hi = N3.frac (-1896794048061) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1896794048442 : Int) * 549755813888 = (-948397024221 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082E2LogY) * q11EdgeS002G003082E2LogP6) / ((1 : Rat) - (q11EdgeS002G003082E2LogY ^ 2))))) + ((q11EdgeS002G003082E2LogK : Rat) * L2.hi))) = q11EdgeS002G003082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1896794048061 : Int) * 1099511627776 = (-1896794048061 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G003082E2LogY * q11EdgeS002G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082E2LogY) * q11EdgeS002G003082E2LogP6) / ((1 : Rat) - (q11EdgeS002G003082E2LogY ^ 2))))) + ((q11EdgeS002G003082E2LogUp - q11EdgeS002G003082E2LogDown) / q11EdgeS002G003082E2LogDown)) + ((q11EdgeS002G003082E2LogK : Rat) * L2.lo))) = q11EdgeS002G003082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G003082E2LogValue : QI := ⟨((-948397024221 : Rat) / 549755813888), ((-1896794048061 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082E2LogValue_exact : logI q11EdgeS002G003082E2LogArgument = q11EdgeS002G003082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082E2LogArgument q11EdgeS002G003082E2LogK q11EdgeS002G003082E2LogPositive q11EdgeS002G003082E2LogValue q11EdgeS002G003082E2LogK_exact q11EdgeS002G003082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E2LogArgument = N3.frac (280655250232130755132849823997565049986801) (1575379045110745365820642712480070025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt7 : (0 : Int) * 1575379045110745365820642712480070025000000 < (280655250232130755132849823997565049986801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280655250232130755132849823997565049986800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082E2LogPositive.lo = N3.frac (-948397024221) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G003082E2LogPositive.hi = N3.frac (-1896794048061) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G003082E2LogValue.lo = N3.frac (-948397024221) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G003082E2LogValue.hi = N3.frac (-1896794048061) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-948397024221 : Int) * 549755813888 = (-948397024221 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G003082E2LogPositive.lo = q11EdgeS002G003082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1896794048061 : Int) * 1099511627776 = (-1896794048061 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G003082E2LogPositive.hi = q11EdgeS002G003082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082E2AtanMagnitude : Rat := ((496945723099139317849 : Rat) / 183576138225000000000)
def q11EdgeS002G003082E2AtanReduced : Rat := ((183576138225000000000 : Rat) / 496945723099139317849)
def q11EdgeS002G003082E2AtanRatio : Rat := ((13962284105932981303 : Rat) / 127727001801268074788)
def q11EdgeS002G003082E2AtanDown : Rat := ((120191451363 : Rat) / 1099511627776)
def q11EdgeS002G003082E2AtanUp : Rat := ((30047862841 : Rat) / 274877906944)
def q11EdgeS002G003082E2AtanIndex : Nat := 1
theorem q11EdgeS002G003082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082E2AtanArgument = q11EdgeS002G003082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082E2AtanArgument = N3.frac (496945723099139317849) (183576138225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (0 : Int) * 183576138225000000000 ≤ (496945723099139317849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 496945723099139317849 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082E2AtanMagnitude = N3.frac (496945723099139317849) (183576138225000000000) := rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (496945723099139317849 : Int) * 183576138225000000000 = (496945723099139317849 : Int) * 183576138225000000000 := rfl
  have hBridge11 : q11EdgeS002G003082E2AtanArgument = q11EdgeS002G003082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082E2AtanMagnitude = q11EdgeS002G003082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G003082E2AtanMagnitude = N3.frac (496945723099139317849) (183576138225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (1 : Int) * 183576138225000000000 < (496945723099139317849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313369584874139317848 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (496945723099139317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (496945723099139317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 183576138225000000000 * (496945723099139317849 : Int) = (183576138225000000000 : Int) * 1 * (496945723099139317849 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082E2AtanMagnitude) = N3.frac (183576138225000000000) (496945723099139317849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082E2AtanReduced = N3.frac (183576138225000000000) (496945723099139317849) := rfl
  have hInt14 : (496945723099139317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (496945723099139317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (183576138225000000000 : Int) * 496945723099139317849 = (183576138225000000000 : Int) * 496945723099139317849 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082E2AtanMagnitude) = q11EdgeS002G003082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082E2AtanIndex_exact : atIdx q11EdgeS002G003082E2AtanReduced = q11EdgeS002G003082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G003082E2AtanReduced = N3.frac (183576138225000000000) (496945723099139317849) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (496945723099139317849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496945723099139317848 rfl
  have hInt12 : (1 : Int) * 496945723099139317849 ≤ (183576138225000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 971663382700860682151 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G003082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (496945723099139317849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496945723099139317848 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (183576138225000000000 : Int) * 8 < (3 : Int) * 496945723099139317849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22228063497417953546 rfl
  have hBridge25 : q11EdgeS002G003082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G003082E2AtanIndex]
theorem q11EdgeS002G003082E2AtanRatio_exact : (q11EdgeS002G003082E2AtanReduced - (q11EdgeS002G003082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082E2AtanReduced * ((q11EdgeS002G003082E2AtanIndex : Rat) / 4)) = q11EdgeS002G003082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G003082E2AtanReduced = N3.frac (183576138225000000000) (496945723099139317849) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G003082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G003082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G003082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (496945723099139317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1987782892396557271396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((183576138225000000000 : Int) * 4 - (1 : Int) * 496945723099139317849) * (1987782892396557271396 : Int) = (237358829800860682151 : Int) * 496945723099139317849 * 4 := rfl
  have hBridge16 : (q11EdgeS002G003082E2AtanReduced - ((q11EdgeS002G003082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (237358829800860682151) (1987782892396557271396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (496945723099139317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (496945723099139317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183576138225000000000 : Int) * (1 : Int) * (496945723099139317849 : Int) = (45894034556250000000 : Int) * 496945723099139317849 * 4 := rfl
  have hBridge22 : (q11EdgeS002G003082E2AtanReduced * ((q11EdgeS002G003082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (45894034556250000000) (496945723099139317849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (496945723099139317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (496945723099139317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 496945723099139317849 + (45894034556250000000 : Int) * 1) * (496945723099139317849 : Int) = (542839757655389317849 : Int) * 1 * 496945723099139317849 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082E2AtanReduced * ((q11EdgeS002G003082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (542839757655389317849) (496945723099139317849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1987782892396557271396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (496945723099139317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127727001801268074788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (542839757655389317849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (237358829800860682151 : Int) * 496945723099139317849 * (127727001801268074788 : Int) = (13962284105932981303 : Int) * 1987782892396557271396 * (542839757655389317849 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082E2AtanReduced - ((q11EdgeS002G003082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082E2AtanReduced * ((q11EdgeS002G003082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13962284105932981303) (127727001801268074788) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082E2AtanRatio = N3.frac (13962284105932981303) (127727001801268074788) := rfl
  have hInt35 : (127727001801268074788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (127727001801268074788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13962284105932981303 : Int) * 127727001801268074788 = (13962284105932981303 : Int) * 127727001801268074788 := rfl
  have hBridge38 : ((q11EdgeS002G003082E2AtanReduced - ((q11EdgeS002G003082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082E2AtanReduced * ((q11EdgeS002G003082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082E2AtanDown_exact : rdn q11EdgeS002G003082E2AtanRatio = q11EdgeS002G003082E2AtanDown := by
  have hBridge1 : q11EdgeS002G003082E2AtanRatio = N3.frac (13962284105932981303) (127727001801268074788) := rfl
  have hInt2 : 0 < (127727001801268074788 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (120191451363 : Int) * 127727001801268074788 ≤ (13962284105932981303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46419889019554936084 rfl
  have hInt4 : (13962284105932981303 : Int) * 1099511627776 < ((120191451363 : Int)+1) * 127727001801268074788 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81307112781713138703 rfl
  have hBridge5 : (rdn q11EdgeS002G003082E2AtanRatio) = N3.frac (120191451363) 1099511627776 := root129_rdn_cert (120191451363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120191451363 : Int) * 1099511627776 = (120191451363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082E2AtanRatio) = q11EdgeS002G003082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082E2AtanUp_exact : rup q11EdgeS002G003082E2AtanRatio = q11EdgeS002G003082E2AtanUp := by
  have hBridge1 : q11EdgeS002G003082E2AtanRatio = N3.frac (13962284105932981303) (127727001801268074788) := rfl
  have hInt2 : 0 < (127727001801268074788 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((120191451364 : Int)-1) * 127727001801268074788 < (13962284105932981303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46419889019554936083 rfl
  have hInt4 : (13962284105932981303 : Int) * 1099511627776 ≤ (120191451364 : Int) * 127727001801268074788 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81307112781713138704 rfl
  have hBridge5 : (rup q11EdgeS002G003082E2AtanRatio) = N3.frac (120191451364) 1099511627776 := root129_rup_cert (120191451364 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082E2AtanUp = N3.frac (30047862841) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120191451364 : Int) * 274877906944 = (30047862841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082E2AtanRatio) = q11EdgeS002G003082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082E2AtanH0 : Rat := ((990234444813479469401520144016289572210702438500642697231709554783698969906144691446850964179809377725071842592196488760357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G003082E2AtanH1 : Rat := ((816508861504659275587311396001891568789956827629774821289536192277019687920257911894685060060874761 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G003082E2AtanH2 : Rat := ((134896705040273804287939741850523204495712476967214254393450887069053025557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G003082E2AtanH3 : Rat := ((15928563530909934670951459022959101313622967189431 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G003082E2AtanH4 : Rat := ((13168170150934221370748015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G003082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082E2AtanP1 : Rat := ((14445984980744394557769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G003082E2AtanP2 : Rat := ((208686482063892625602003555876876105078257361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G003082E2AtanP3 : Rat := ((3014681785579377351307626527541646667658740230833370343378763987609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G003082E2AtanP4 : Rat := ((43550047796203378529332776061189199288311590310242481311965922711051754808642024550684321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G003082E2AtanP5 : Rat := ((629123336374654525830069399399169115287881966870138340990260471143072649932776865445627448972334076057117039849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G003082E2AtanP6 : Rat := ((9088306268304062920592973363533446962136955197299641958320387631813847200930361759093563516861606360255778617822982318083470705536881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G003082E2AtanH6_exact : hsum (-q11EdgeS002G003082E2AtanDown ^ 2) 6 0 = q11EdgeS002G003082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge8 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (-14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082E2AtanH5_exact : hsum (-q11EdgeS002G003082E2AtanDown ^ 2) 5 1 = q11EdgeS002G003082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge8 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (-14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14445984980744394557769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH6)) = q11EdgeS002G003082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082E2AtanDown ^ 2) 5 0 q11EdgeS002G003082E2AtanH6 q11EdgeS002G003082E2AtanH5 q11EdgeS002G003082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e4657fd1dc6104ef : q11EdgeS002G003082E2AtanH4 = N3.frac (13168170150934221370748015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanH4_exact : hsum (-q11EdgeS002G003082E2AtanDown ^ 2) 4 2 = q11EdgeS002G003082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge8 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (-14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E2AtanH4 = N3.frac (13168170150934221370748015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4657fd1dc6104ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14445984980744394557769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14445984980744394557769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH5) = N3.frac (-14445984980744394557769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14445984980744394557769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13168170150934221370748015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH5)) = N3.frac (13168170150934221370748015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13168170150934221370748015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13168170150934221370748015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH5)) = q11EdgeS002G003082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082E2AtanDown ^ 2) 4 1 q11EdgeS002G003082E2AtanH5 q11EdgeS002G003082E2AtanH4 q11EdgeS002G003082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0305ed42d3213e86 : q11EdgeS002G003082E2AtanH3 = N3.frac (15928563530909934670951459022959101313622967189431) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanH3_exact : hsum (-q11EdgeS002G003082E2AtanDown ^ 2) 3 3 = q11EdgeS002G003082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge8 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (-14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E2AtanH3 = N3.frac (15928563530909934670951459022959101313622967189431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0305ed42d3213e86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082E2AtanH4 = N3.frac (13168170150934221370748015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4657fd1dc6104ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14445984980744394557769 : Int) * (13168170150934221370748015 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-21136354247142489898439162417144557513184397615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH4) = N3.frac (-21136354247142489898439162417144557513184397615) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-21136354247142489898439162417144557513184397615 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15928563530909934670951459022959101313622967189431 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH4)) = N3.frac (15928563530909934670951459022959101313622967189431) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15928563530909934670951459022959101313622967189431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15928563530909934670951459022959101313622967189431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH4)) = q11EdgeS002G003082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082E2AtanDown ^ 2) 3 2 q11EdgeS002G003082E2AtanH4 q11EdgeS002G003082E2AtanH3 q11EdgeS002G003082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a34fe76aeb79d901 : q11EdgeS002G003082E2AtanH2 = N3.frac (134896705040273804287939741850523204495712476967214254393450887069053025557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanH2_exact : hsum (-q11EdgeS002G003082E2AtanDown ^ 2) 2 4 = q11EdgeS002G003082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge8 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (-14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E2AtanH2 = N3.frac (134896705040273804287939741850523204495712476967214254393450887069053025557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a34fe76aeb79d901
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082E2AtanH3 = N3.frac (15928563530909934670951459022959101313622967189431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0305ed42d3213e86
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14445984980744394557769 : Int) * (15928563530909934670951459022959101313622967189431 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-230103789532357817994833141336304244600756618441681076382558086095739439 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH3) = N3.frac (-230103789532357817994833141336304244600756618441681076382558086095739439) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-230103789532357817994833141336304244600756618441681076382558086095739439 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134896705040273804287939741850523204495712476967214254393450887069053025557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH3)) = N3.frac (134896705040273804287939741850523204495712476967214254393450887069053025557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134896705040273804287939741850523204495712476967214254393450887069053025557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134896705040273804287939741850523204495712476967214254393450887069053025557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH3)) = q11EdgeS002G003082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082E2AtanDown ^ 2) 2 3 q11EdgeS002G003082E2AtanH3 q11EdgeS002G003082E2AtanH2 q11EdgeS002G003082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aba598acface5d65 : q11EdgeS002G003082E2AtanH1 = N3.frac (816508861504659275587311396001891568789956827629774821289536192277019687920257911894685060060874761) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanH1_exact : hsum (-q11EdgeS002G003082E2AtanDown ^ 2) 1 5 = q11EdgeS002G003082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge8 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (-14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E2AtanH1 = N3.frac (816508861504659275587311396001891568789956827629774821289536192277019687920257911894685060060874761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aba598acface5d65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082E2AtanH2 = N3.frac (134896705040273804287939741850523204495712476967214254393450887069053025557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a34fe76aeb79d901
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14445984980744394557769 : Int) * (134896705040273804287939741850523204495712476967214254393450887069053025557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1948715774963702044923986957795331777361471159178831713358275578178302168429566621385114469902333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH2) = N3.frac (-1948715774963702044923986957795331777361471159178831713358275578178302168429566621385114469902333) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1948715774963702044923986957795331777361471159178831713358275578178302168429566621385114469902333 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816508861504659275587311396001891568789956827629774821289536192277019687920257911894685060060874761 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH2)) = N3.frac (816508861504659275587311396001891568789956827629774821289536192277019687920257911894685060060874761) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816508861504659275587311396001891568789956827629774821289536192277019687920257911894685060060874761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816508861504659275587311396001891568789956827629774821289536192277019687920257911894685060060874761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH2)) = q11EdgeS002G003082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082E2AtanDown ^ 2) 1 4 q11EdgeS002G003082E2AtanH2 q11EdgeS002G003082E2AtanH1 q11EdgeS002G003082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6daf412a3b9d4a40 : q11EdgeS002G003082E2AtanH0 = N3.frac (990234444813479469401520144016289572210702438500642697231709554783698969906144691446850964179809377725071842592196488760357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanH0_exact : hsum (-q11EdgeS002G003082E2AtanDown ^ 2) 0 6 = q11EdgeS002G003082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge8 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (-14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E2AtanH0 = N3.frac (990234444813479469401520144016289572210702438500642697231709554783698969906144691446850964179809377725071842592196488760357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6daf412a3b9d4a40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082E2AtanH1 = N3.frac (816508861504659275587311396001891568789956827629774821289536192277019687920257911894685060060874761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aba598acface5d65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14445984980744394557769 : Int) * (816508861504659275587311396001891568789956827629774821289536192277019687920257911894685060060874761 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3931758249980337616008737204869999406234291738608355208094297484450364570339168485562496833043687377750878617311296189403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH1) = N3.frac (-3931758249980337616008737204869999406234291738608355208094297484450364570339168485562496833043687377750878617311296189403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3931758249980337616008737204869999406234291738608355208094297484450364570339168485562496833043687377750878617311296189403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990234444813479469401520144016289572210702438500642697231709554783698969906144691446850964179809377725071842592196488760357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH1)) = N3.frac (990234444813479469401520144016289572210702438500642697231709554783698969906144691446850964179809377725071842592196488760357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990234444813479469401520144016289572210702438500642697231709554783698969906144691446850964179809377725071842592196488760357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990234444813479469401520144016289572210702438500642697231709554783698969906144691446850964179809377725071842592196488760357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082E2AtanDown ^ 2)) * q11EdgeS002G003082E2AtanH1)) = q11EdgeS002G003082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082E2AtanDown ^ 2) 0 5 q11EdgeS002G003082E2AtanH1 q11EdgeS002G003082E2AtanH0 q11EdgeS002G003082E2AtanH1_exact hBridge33
theorem q11EdgeS002G003082E2AtanP0_exact : (q11EdgeS002G003082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G003082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ed42c3bef2343ad : q11EdgeS002G003082E2AtanP1 = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanP1_exact : (q11EdgeS002G003082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G003082E2AtanP1 = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ed42c3bef2343ad
  have hBridge2 : q11EdgeS002G003082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge10 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14445984980744394557769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E2AtanP0 * (q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14445984980744394557769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14445984980744394557769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082E2AtanP0 * (q11EdgeS002G003082E2AtanDown ^ 2)) = q11EdgeS002G003082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E2AtanDown ^ 2) 0 q11EdgeS002G003082E2AtanP0 q11EdgeS002G003082E2AtanP1 q11EdgeS002G003082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6bf51c0cdc4f7672 : q11EdgeS002G003082E2AtanP2 = N3.frac (208686482063892625602003555876876105078257361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanP2_exact : (q11EdgeS002G003082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G003082E2AtanP2 = N3.frac (208686482063892625602003555876876105078257361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6bf51c0cdc4f7672
  have hBridge2 : q11EdgeS002G003082E2AtanP1 = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ed42c3bef2343ad
  have hBridge3 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge10 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14445984980744394557769 : Int) * (14445984980744394557769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (208686482063892625602003555876876105078257361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E2AtanP1 * (q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (208686482063892625602003555876876105078257361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208686482063892625602003555876876105078257361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (208686482063892625602003555876876105078257361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082E2AtanP1 * (q11EdgeS002G003082E2AtanDown ^ 2)) = q11EdgeS002G003082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E2AtanDown ^ 2) 1 q11EdgeS002G003082E2AtanP1 q11EdgeS002G003082E2AtanP2 q11EdgeS002G003082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_14bc51efa69d4d26 : q11EdgeS002G003082E2AtanP3 = N3.frac (3014681785579377351307626527541646667658740230833370343378763987609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanP3_exact : (q11EdgeS002G003082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G003082E2AtanP3 = N3.frac (3014681785579377351307626527541646667658740230833370343378763987609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14bc51efa69d4d26
  have hBridge2 : q11EdgeS002G003082E2AtanP2 = N3.frac (208686482063892625602003555876876105078257361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6bf51c0cdc4f7672
  have hBridge3 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge10 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208686482063892625602003555876876105078257361 : Int) * (14445984980744394557769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3014681785579377351307626527541646667658740230833370343378763987609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E2AtanP2 * (q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (3014681785579377351307626527541646667658740230833370343378763987609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3014681785579377351307626527541646667658740230833370343378763987609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3014681785579377351307626527541646667658740230833370343378763987609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082E2AtanP2 * (q11EdgeS002G003082E2AtanDown ^ 2)) = q11EdgeS002G003082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E2AtanDown ^ 2) 2 q11EdgeS002G003082E2AtanP2 q11EdgeS002G003082E2AtanP3 q11EdgeS002G003082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_369dc9cfd75e8630 : q11EdgeS002G003082E2AtanP4 = N3.frac (43550047796203378529332776061189199288311590310242481311965922711051754808642024550684321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanP4_exact : (q11EdgeS002G003082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G003082E2AtanP4 = N3.frac (43550047796203378529332776061189199288311590310242481311965922711051754808642024550684321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_369dc9cfd75e8630
  have hBridge2 : q11EdgeS002G003082E2AtanP3 = N3.frac (3014681785579377351307626527541646667658740230833370343378763987609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14bc51efa69d4d26
  have hBridge3 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge10 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3014681785579377351307626527541646667658740230833370343378763987609 : Int) * (14445984980744394557769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (43550047796203378529332776061189199288311590310242481311965922711051754808642024550684321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E2AtanP3 * (q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (43550047796203378529332776061189199288311590310242481311965922711051754808642024550684321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43550047796203378529332776061189199288311590310242481311965922711051754808642024550684321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (43550047796203378529332776061189199288311590310242481311965922711051754808642024550684321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082E2AtanP3 * (q11EdgeS002G003082E2AtanDown ^ 2)) = q11EdgeS002G003082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E2AtanDown ^ 2) 3 q11EdgeS002G003082E2AtanP3 q11EdgeS002G003082E2AtanP4 q11EdgeS002G003082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_609143a570426d5e : q11EdgeS002G003082E2AtanP5 = N3.frac (629123336374654525830069399399169115287881966870138340990260471143072649932776865445627448972334076057117039849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanP5_exact : (q11EdgeS002G003082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G003082E2AtanP5 = N3.frac (629123336374654525830069399399169115287881966870138340990260471143072649932776865445627448972334076057117039849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_609143a570426d5e
  have hBridge2 : q11EdgeS002G003082E2AtanP4 = N3.frac (43550047796203378529332776061189199288311590310242481311965922711051754808642024550684321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_369dc9cfd75e8630
  have hBridge3 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge10 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43550047796203378529332776061189199288311590310242481311965922711051754808642024550684321 : Int) * (14445984980744394557769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (629123336374654525830069399399169115287881966870138340990260471143072649932776865445627448972334076057117039849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E2AtanP4 * (q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (629123336374654525830069399399169115287881966870138340990260471143072649932776865445627448972334076057117039849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (629123336374654525830069399399169115287881966870138340990260471143072649932776865445627448972334076057117039849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (629123336374654525830069399399169115287881966870138340990260471143072649932776865445627448972334076057117039849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082E2AtanP4 * (q11EdgeS002G003082E2AtanDown ^ 2)) = q11EdgeS002G003082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E2AtanDown ^ 2) 4 q11EdgeS002G003082E2AtanP4 q11EdgeS002G003082E2AtanP5 q11EdgeS002G003082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6e5fdb596b9d2178 : q11EdgeS002G003082E2AtanP6 = N3.frac (9088306268304062920592973363533446962136955197299641958320387631813847200930361759093563516861606360255778617822982318083470705536881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanP6_exact : (q11EdgeS002G003082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G003082E2AtanP6 = N3.frac (9088306268304062920592973363533446962136955197299641958320387631813847200930361759093563516861606360255778617822982318083470705536881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6e5fdb596b9d2178
  have hBridge2 : q11EdgeS002G003082E2AtanP5 = N3.frac (629123336374654525830069399399169115287881966870138340990260471143072649932776865445627448972334076057117039849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_609143a570426d5e
  have hBridge3 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120191451363 : Int) * (120191451363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14445984980744394557769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E2AtanDown ^ 2) = (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanDown) := pow_two q11EdgeS002G003082E2AtanDown
  have hBridge10 : (q11EdgeS002G003082E2AtanDown ^ 2) = N3.frac (14445984980744394557769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (629123336374654525830069399399169115287881966870138340990260471143072649932776865445627448972334076057117039849 : Int) * (14445984980744394557769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9088306268304062920592973363533446962136955197299641958320387631813847200930361759093563516861606360255778617822982318083470705536881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E2AtanP5 * (q11EdgeS002G003082E2AtanDown ^ 2)) = N3.frac (9088306268304062920592973363533446962136955197299641958320387631813847200930361759093563516861606360255778617822982318083470705536881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9088306268304062920592973363533446962136955197299641958320387631813847200930361759093563516861606360255778617822982318083470705536881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9088306268304062920592973363533446962136955197299641958320387631813847200930361759093563516861606360255778617822982318083470705536881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082E2AtanP5 * (q11EdgeS002G003082E2AtanDown ^ 2)) = q11EdgeS002G003082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E2AtanDown ^ 2) 5 q11EdgeS002G003082E2AtanP5 q11EdgeS002G003082E2AtanP6 q11EdgeS002G003082E2AtanP5_exact hBridge19
def q11EdgeS002G003082E2AtanSeries : QI := ⟨((1870486654271567202178645802346168236331574273416185353967851827390007669839660533915621510152335326834132553910988320441997981096938154058209130395699241919053 : Rat) / (5005 * 2 ^ 520)), ((1870486654288032652948007908635635251875328938078904624115808693488793250208865274259251249234100387535015812929906319313688121329585075794286622185843172728243 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G003082E2AtanShifted : QI := ⟨((579739891070667272772549497625679705243240487978099793758964133889607912447492558307211506850464316889285205779257601641731741796652235866801086708246773240101673780061302461 : Rat) / (477313995361328125 * 2 ^ 520)), ((579739891072237540526505378608881754228458448160492070828093161234884060665954932990291548994731430502581396996720959464088109696657698840448517828173465498123212801705611587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G003082E2AtanPositive : QI := ⟨((1993745995423373229470491135598384740985922975609721991159438208395406734243456361743998000749700497440382694780818273248159580909979200649229679058339306073375111612977278653 : Rat) / (477313995361328125 * 2 ^ 520)), ((1993745995424943497232638676577846885000848943008425335106989382460905652097600673075738617719470309127274269404327206223786042737013882700577676362772076527512605274914001219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G003082E2AtanValue : QI := ⟨((669017911449 : Rat) / 549755813888), ((334508955725 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_092d0e16e6f7315d : q11EdgeS002G003082E2AtanSeries.lo = N3.frac (1870486654271567202178645802346168236331574273416185353967851827390007669839660533915621510152335326834132553910988320441997981096938154058209130395699241919053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_085053db5d00c7a3 : q11EdgeS002G003082E2AtanSeries.hi = N3.frac (1870486654288032652948007908635635251875328938078904624115808693488793250208865274259251249234100387535015812929906319313688121329585075794286622185843172728243) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanSeries_exact : atser q11EdgeS002G003082E2AtanRatio = q11EdgeS002G003082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082E2AtanRatio q11EdgeS002G003082E2AtanDown q11EdgeS002G003082E2AtanUp q11EdgeS002G003082E2AtanH0 q11EdgeS002G003082E2AtanP6 q11EdgeS002G003082E2AtanSeries
    q11EdgeS002G003082E2AtanDown_exact q11EdgeS002G003082E2AtanUp_exact q11EdgeS002G003082E2AtanH0_exact q11EdgeS002G003082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E2AtanDown = N3.frac (120191451363) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082E2AtanUp = N3.frac (30047862841) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G003082E2AtanH0 = N3.frac (990234444813479469401520144016289572210702438500642697231709554783698969906144691446850964179809377725071842592196488760357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6daf412a3b9d4a40
  have hBridge7 : q11EdgeS002G003082E2AtanP6 = N3.frac (9088306268304062920592973363533446962136955197299641958320387631813847200930361759093563516861606360255778617822982318083470705536881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6e5fdb596b9d2178
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (120191451363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120191451363 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (120191451363 : Int) * (990234444813479469401520144016289572210702438500642697231709554783698969906144691446850964179809377725071842592196488760357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (119017715111766625253371855107798623598086718525115495388566153695127338726707590356874829760727214009454267954600776122179824528016591 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanH0) = N3.frac (119017715111766625253371855107798623598086718525115495388566153695127338726707590356874829760727214009454267954600776122179824528016591) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (120191451363 : Int) * (9088306268304062920592973363533446962136955197299641958320387631813847200930361759093563516861606360255778617822982318083470705536881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1092336720818915807015742089142684808373423953141149985370778943220460767320535263718089162403222991250733871983766344227538464678771327514218803 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanP6) = N3.frac (1092336720818915807015742089142684808373423953141149985370778943220460767320535263718089162403222991250733871983766344227538464678771327514218803) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1092336720818915807015742089142684808373423953141149985370778943220460767320535263718089162403222991250733871983766344227538464678771327514218803 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1092336720818915807015742089142684808373423953141149985370778943220460767320535263718089162403222991250733871983766344227538464678771327514218803 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanP6) / (13 : Rat)) = N3.frac (1092336720818915807015742089142684808373423953141149985370778943220460767320535263718089162403222991250733871983766344227538464678771327514218803) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((119017715111766625253371855107798623598086718525115495388566153695127338726707590356874829760727214009454267954600776122179824528016591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1092336720818915807015742089142684808373423953141149985370778943220460767320535263718089162403222991250733871983766344227538464678771327514218803 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1870486654271567202178645802346168236331574273416185353967851827390007669839660533915621510152335326834132553910988320441997981096938154058209130395699241919053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanH0) - ((q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanP6) / (13 : Rat))) = N3.frac (1870486654271567202178645802346168236331574273416185353967851827390007669839660533915621510152335326834132553910988320441997981096938154058209130395699241919053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((119017715111766625253371855107798623598086718525115495388566153695127338726707590356874829760727214009454267954600776122179824528016591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1092336720818915807015742089142684808373423953141149985370778943220460767320535263718089162403222991250733871983766344227538464678771327514218803 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1870486654272408301453676367517570357740214140718632890411770512878743169625940288706458322305398255489183035614251385523425481181993358676011784317885190397363 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanH0) + ((q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanP6) / (13 : Rat))) = N3.frac (1870486654272408301453676367517570357740214140718632890411770512878743169625940288706458322305398255489183035614251385523425481181993358676011784317885190397363) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30047862841 : Int) * 1099511627776 - (120191451363 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G003082E2AtanUp - q11EdgeS002G003082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1870486654272408301453676367517570357740214140718632890411770512878743169625940288706458322305398255489183035614251385523425481181993358676011784317885190397363 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1870486654288032652948007908635635251875328938078904624115808693488793250208865274259251249234100387535015812929906319313688121329585075794286622185843172728243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanH0) + ((q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G003082E2AtanUp - q11EdgeS002G003082E2AtanDown)) = N3.frac (1870486654288032652948007908635635251875328938078904624115808693488793250208865274259251249234100387535015812929906319313688121329585075794286622185843172728243) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082E2AtanSeries.lo = N3.frac (1870486654271567202178645802346168236331574273416185353967851827390007669839660533915621510152335326834132553910988320441997981096938154058209130395699241919053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_092d0e16e6f7315d
  have hBridge52 : q11EdgeS002G003082E2AtanSeries.hi = N3.frac (1870486654288032652948007908635635251875328938078904624115808693488793250208865274259251249234100387535015812929906319313688121329585075794286622185843172728243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_085053db5d00c7a3
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1870486654271567202178645802346168236331574273416185353967851827390007669839660533915621510152335326834132553910988320441997981096938154058209130395699241919053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1870486654271567202178645802346168236331574273416185353967851827390007669839660533915621510152335326834132553910988320441997981096938154058209130395699241919053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanH0) - ((q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanP6) / (13 : Rat))) = q11EdgeS002G003082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1870486654288032652948007908635635251875328938078904624115808693488793250208865274259251249234100387535015812929906319313688121329585075794286622185843172728243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1870486654288032652948007908635635251875328938078904624115808693488793250208865274259251249234100387535015812929906319313688121329585075794286622185843172728243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanH0) + ((q11EdgeS002G003082E2AtanDown * q11EdgeS002G003082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G003082E2AtanUp - q11EdgeS002G003082E2AtanDown)) = q11EdgeS002G003082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5ffc62b483d1fb3a : q11EdgeS002G003082E2AtanShifted.lo = N3.frac (579739891070667272772549497625679705243240487978099793758964133889607912447492558307211506850464316889285205779257601641731741796652235866801086708246773240101673780061302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a118bd5d8025f7c7 : q11EdgeS002G003082E2AtanShifted.hi = N3.frac (579739891072237540526505378608881754228458448160492070828093161234884060665954932990291548994731430502581396996720959464088109696657698840448517828173465498123212801705611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanShifted_exact : atanS q11EdgeS002G003082E2AtanReduced = q11EdgeS002G003082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082E2AtanReduced q11EdgeS002G003082E2AtanRatio q11EdgeS002G003082E2AtanIndex q11EdgeS002G003082E2AtanSeries q11EdgeS002G003082E2AtanShifted
    q11EdgeS002G003082E2AtanIndex_exact q11EdgeS002G003082E2AtanRatio_exact q11EdgeS002G003082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G003082E2AtanSeries.lo = N3.frac (1870486654271567202178645802346168236331574273416185353967851827390007669839660533915621510152335326834132553910988320441997981096938154058209130395699241919053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_092d0e16e6f7315d
  have hBridge9 : q11EdgeS002G003082E2AtanSeries.hi = N3.frac (1870486654288032652948007908635635251875328938078904624115808693488793250208865274259251249234100387535015812929906319313688121329585075794286622185843172728243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_085053db5d00c7a3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1870486654271567202178645802346168236331574273416185353967851827390007669839660533915621510152335326834132553910988320441997981096938154058209130395699241919053 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (579739891070667272772549497625679705243240487978099793758964133889607912447492558307211506850464316889285205779257601641731741796652235866801086708246773240101673780061302461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G003082E2AtanSeries.lo) = N3.frac (579739891070667272772549497625679705243240487978099793758964133889607912447492558307211506850464316889285205779257601641731741796652235866801086708246773240101673780061302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1870486654288032652948007908635635251875328938078904624115808693488793250208865274259251249234100387535015812929906319313688121329585075794286622185843172728243 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (579739891072237540526505378608881754228458448160492070828093161234884060665954932990291548994731430502581396996720959464088109696657698840448517828173465498123212801705611587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G003082E2AtanSeries.hi) = N3.frac (579739891072237540526505378608881754228458448160492070828093161234884060665954932990291548994731430502581396996720959464088109696657698840448517828173465498123212801705611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G003082E2AtanShifted.lo = N3.frac (579739891070667272772549497625679705243240487978099793758964133889607912447492558307211506850464316889285205779257601641731741796652235866801086708246773240101673780061302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ffc62b483d1fb3a
  have hBridge21 : q11EdgeS002G003082E2AtanShifted.hi = N3.frac (579739891072237540526505378608881754228458448160492070828093161234884060665954932990291548994731430502581396996720959464088109696657698840448517828173465498123212801705611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a118bd5d8025f7c7
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (579739891070667272772549497625679705243240487978099793758964133889607912447492558307211506850464316889285205779257601641731741796652235866801086708246773240101673780061302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (579739891070667272772549497625679705243240487978099793758964133889607912447492558307211506850464316889285205779257601641731741796652235866801086708246773240101673780061302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G003082E2AtanSeries.lo) = q11EdgeS002G003082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (579739891072237540526505378608881754228458448160492070828093161234884060665954932990291548994731430502581396996720959464088109696657698840448517828173465498123212801705611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (579739891072237540526505378608881754228458448160492070828093161234884060665954932990291548994731430502581396996720959464088109696657698840448517828173465498123212801705611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G003082E2AtanSeries.hi) = q11EdgeS002G003082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G003082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_15d8e0754f40a448 : q11EdgeS002G003082E2AtanPositive.lo = N3.frac (1993745995423373229470491135598384740985922975609721991159438208395406734243456361743998000749700497440382694780818273248159580909979200649229679058339306073375111612977278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b285d994d8725702 : q11EdgeS002G003082E2AtanPositive.hi = N3.frac (1993745995424943497232638676577846885000848943008425335106989382460905652097600673075738617719470309127274269404327206223786042737013882700577676362772076527512605274914001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E2AtanPositive_exact : atanP q11EdgeS002G003082E2AtanMagnitude = q11EdgeS002G003082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082E2AtanMagnitude q11EdgeS002G003082E2AtanReduced q11EdgeS002G003082E2AtanShifted q11EdgeS002G003082E2AtanPositive
    q11EdgeS002G003082E2AtanReduced_exact q11EdgeS002G003082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E2AtanMagnitude = N3.frac (496945723099139317849) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (1 : Int) * 183576138225000000000 < (496945723099139317849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313369584874139317848 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082E2AtanShifted.lo = N3.frac (579739891070667272772549497625679705243240487978099793758964133889607912447492558307211506850464316889285205779257601641731741796652235866801086708246773240101673780061302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ffc62b483d1fb3a
  have hBridge24 : q11EdgeS002G003082E2AtanShifted.hi = N3.frac (579739891072237540526505378608881754228458448160492070828093161234884060665954932990291548994731430502581396996720959464088109696657698840448517828173465498123212801705611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a118bd5d8025f7c7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (579739891072237540526505378608881754228458448160492070828093161234884060665954932990291548994731430502581396996720959464088109696657698840448517828173465498123212801705611587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1993745995423373229470491135598384740985922975609721991159438208395406734243456361743998000749700497440382694780818273248159580909979200649229679058339306073375111612977278653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082E2AtanShifted.hi) = N3.frac (1993745995423373229470491135598384740985922975609721991159438208395406734243456361743998000749700497440382694780818273248159580909979200649229679058339306073375111612977278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (579739891070667272772549497625679705243240487978099793758964133889607912447492558307211506850464316889285205779257601641731741796652235866801086708246773240101673780061302461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1993745995424943497232638676577846885000848943008425335106989382460905652097600673075738617719470309127274269404327206223786042737013882700577676362772076527512605274914001219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082E2AtanShifted.lo) = N3.frac (1993745995424943497232638676577846885000848943008425335106989382460905652097600673075738617719470309127274269404327206223786042737013882700577676362772076527512605274914001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082E2AtanPositive.lo = N3.frac (1993745995423373229470491135598384740985922975609721991159438208395406734243456361743998000749700497440382694780818273248159580909979200649229679058339306073375111612977278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15d8e0754f40a448
  have hBridge46 : q11EdgeS002G003082E2AtanPositive.hi = N3.frac (1993745995424943497232638676577846885000848943008425335106989382460905652097600673075738617719470309127274269404327206223786042737013882700577676362772076527512605274914001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b285d994d8725702
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1993745995423373229470491135598384740985922975609721991159438208395406734243456361743998000749700497440382694780818273248159580909979200649229679058339306073375111612977278653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1993745995423373229470491135598384740985922975609721991159438208395406734243456361743998000749700497440382694780818273248159580909979200649229679058339306073375111612977278653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082E2AtanShifted.hi) = q11EdgeS002G003082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1993745995424943497232638676577846885000848943008425335106989382460905652097600673075738617719470309127274269404327206223786042737013882700577676362772076527512605274914001219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1993745995424943497232638676577846885000848943008425335106989382460905652097600673075738617719470309127274269404327206223786042737013882700577676362772076527512605274914001219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082E2AtanShifted.lo) = q11EdgeS002G003082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082E2AtanValue_exact : atanI q11EdgeS002G003082E2AtanArgument = q11EdgeS002G003082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082E2AtanArgument q11EdgeS002G003082E2AtanMagnitude q11EdgeS002G003082E2AtanPositive q11EdgeS002G003082E2AtanValue
    q11EdgeS002G003082E2AtanMagnitude_exact q11EdgeS002G003082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E2AtanArgument = N3.frac (496945723099139317849) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (0 : Int) * 183576138225000000000 ≤ (496945723099139317849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 496945723099139317849 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082E2AtanPositive.lo = N3.frac (1993745995423373229470491135598384740985922975609721991159438208395406734243456361743998000749700497440382694780818273248159580909979200649229679058339306073375111612977278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15d8e0754f40a448
  have hBridge10 : q11EdgeS002G003082E2AtanPositive.hi = N3.frac (1993745995424943497232638676577846885000848943008425335106989382460905652097600673075738617719470309127274269404327206223786042737013882700577676362772076527512605274914001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b285d994d8725702
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1338035822898 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1993745995423373229470491135598384740985922975609721991159438208395406734243456361743998000749700497440382694780818273248159580909979200649229679058339306073375111612977278653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 533774708875044592658614634974472690209903119264232641551458183373869493078295761991818625661577593580176536049960337320718863588481511824508380691962039830328577462766665728 rfl
  have hInt13 : (1993745995423373229470491135598384740985922975609721991159438208395406734243456361743998000749700497440382694780818273248159580909979200649229679058339306073375111612977278653 : Int) * 1099511627776 < ((1338035822898 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1104557290376974413282986808287740685474526224780321285584929146358245472022243852727258055547537437073842249355883478219394373312734127398682547366520648169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS002G003082E2AtanPositive.lo) = N3.frac (1338035822898) 1099511627776 := root129_rdn_cert (1338035822898 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1338035822900 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1993745995424943497232638676577846885000848943008425335106989382460905652097600673075738617719470309127274269404327206223786042737013882700577676362772076527512605274914001219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 621970372826045166521100542534445769205295870726067680231701665018475227950404247118876176331606218840239003552050898563035852171513203835853115019553762179257458715938258943 rfl
  have hInt17 : (1993745995424943497232638676577846885000848943008425335106989382460905652097600673075738617719470309127274269404327206223786042737013882700577676362772076527512605274914001219 : Int) * 1099511627776 ≤ (1338035822900 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1016361626425973839420500900727767606479133473318486246904685664713639737150135367600200504877508811813779781853792916977077384729702435387337813038928925820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS002G003082E2AtanPositive.hi) = N3.frac (1338035822900) 1099511627776 := root129_rup_cert (1338035822900 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082E2AtanValue.lo = N3.frac (669017911449) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G003082E2AtanValue.hi = N3.frac (334508955725) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1338035822898 : Int) * 549755813888 = (669017911449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082E2AtanPositive.lo) = q11EdgeS002G003082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1338035822900 : Int) * 274877906944 = (334508955725 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082E2AtanPositive.hi) = q11EdgeS002G003082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082E2 : EV := ⟨⟨((-615124490793 : Rat) / 1099511627776), ((-153781122679 : Rat) / 274877906944)⟩, ⟨((-948397024221 : Rat) / 1099511627776), ((-1896794048061 : Rat) / 2199023255552)⟩, ⟨((669017911449 : Rat) / 549755813888), ((334508955725 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G003082E2AtU_exact : edge q11EdgeS002G003082E2U q11EdgeS002G003082Y = q11EdgeS002G003082E2 := by
  refine q11Edge082_exact q11EdgeS002G003082E2U q11EdgeS002G003082Y q11EdgeS002G003082E2LogArgument q11EdgeS002G003082E2AtanArgument q11EdgeS002G003082E2LogValue q11EdgeS002G003082E2AtanValue q11EdgeS002G003082E2
    q11EdgeS002G003082E2LogArgument_exact q11EdgeS002G003082E2AtanArgument_exact q11EdgeS002G003082E2LogValue_exact q11EdgeS002G003082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E2U = N3.frac (496945723099139317849) (1255141045903107005000) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (1255141045903107005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255141045903107004999 rfl
  have hInt18 : (0 : Int) * 1255141045903107005000 ≤ (496945723099139317849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 496945723099139317849 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082E2LogValue.lo = N3.frac (-948397024221) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G003082E2LogValue.hi = N3.frac (-1896794048061) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-948397024221 : Int) * (1099511627776 : Int) = (-948397024221 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.lo) = N3.frac (-948397024221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1896794048061 : Int) * (2199023255552 : Int) = (-1896794048061 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.hi) = N3.frac (-1896794048061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082E2AtanValue.lo = N3.frac (669017911449) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G003082E2AtanValue.hi = N3.frac (334508955725) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-948397024221 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2047908651997 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2047908651997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (496945723099139317849 : Int) * (-2047908651997 : Int) * (1380042174469396319043458170880000 : Int) = (-1017699445907632825607047711594453 : Int) * 1255141045903107005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1017699445907632825607047711594453) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (669017911449 : Int) * (2156315897608431748505403392 : Int) = (383799139334882606368828125 : Int) * 251028209180621401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082E2AtanValue.lo) = N3.frac (383799139334882606368828125) (2156315897608431748505403392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1017699445907632825607047711594453 : Int) * 2156315897608431748505403392 + (383799139334882606368828125 : Int) * 1380042174469396319043458170880000) * (1380042174469396319043458170880000 : Int) = (-772067996733307957530997711594453 : Int) * 1380042174469396319043458170880000 * 2156315897608431748505403392 := rfl
  have hBridge57 : ((q11EdgeS002G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082E2AtanValue.lo)) = N3.frac (-772067996733307957530997711594453) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1896794048061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4095817303613 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4095817303613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (496945723099139317849 : Int) * (-4095817303613 : Int) * (2760084348938792638086916341760000 : Int) = (-2035398891625929330713323343088437 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.hi) - (1 : Rat))) = N3.frac (-2035398891625929330713323343088437) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1078157948804215874252701696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (334508955725 : Int) * (1078157948804215874252701696 : Int) = (191899569667728140900390625 : Int) * 251028209180621401 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082E2AtanValue.hi) = N3.frac (191899569667728140900390625) (1078157948804215874252701696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078157948804215874252701696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2035398891625929330713323343088437 : Int) * 1078157948804215874252701696 + (191899569667728140900390625 : Int) * 2760084348938792638086916341760000) * (2760084348938792638086916341760000 : Int) = (-1544135993276545290008323343088437 : Int) * 2760084348938792638086916341760000 * 1078157948804215874252701696 := rfl
  have hBridge77 : ((q11EdgeS002G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082E2AtanValue.hi)) = N3.frac (-1544135993276545290008323343088437) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1380042174469396319043458170880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-615124490793 : Int) * 1380042174469396319043458170880000 ≤ (-772067996733307957530997711594453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1356992771714604347807174305513472 rfl
  have hInt80 : (-772067996733307957530997711594453 : Int) * 1099511627776 < ((-615124490793 : Int)+1) * 1380042174469396319043458170880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23049402754791971236283865366527 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082E2AtanValue.lo))) = N3.frac (-615124490793) 1099511627776 := root129_rdn_cert (-615124490793 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2760084348938792638086916341760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-615124490716 : Int)-1) * 2760084348938792638086916341760000 < (-1544135993276545290008323343088437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1932437369245724358399234448293887 rfl
  have hInt84 : (-1544135993276545290008323343088437 : Int) * 1099511627776 ≤ (-615124490716 : Int) * 2760084348938792638086916341760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 827646979693068279687681893466112 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082E2AtanValue.hi))) = N3.frac (-615124490716) 1099511627776 := root129_rup_cert (-615124490716 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082E2.g.lo = N3.frac (-615124490793) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-615124490793 : Int) * 1099511627776 = (-615124490793 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082E2AtanValue.lo))) = q11EdgeS002G003082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082E2.g.hi = N3.frac (-153781122679) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-615124490716 : Int) * 274877906944 = (-153781122679 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082E2AtanValue.hi))) = q11EdgeS002G003082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082E2.l.lo = N3.frac (-948397024221) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-948397024221 : Int) * 1099511627776 = (-948397024221 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.lo) = q11EdgeS002G003082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082E2.l.hi = N3.frac (-1896794048061) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1896794048061 : Int) * 2199023255552 = (-1896794048061 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E2LogValue.hi) = q11EdgeS002G003082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082E2.a.lo = N3.frac (669017911449) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (669017911449 : Int) * 549755813888 = (669017911449 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G003082E2AtanValue.lo = q11EdgeS002G003082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082E2.a.hi = N3.frac (334508955725) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (334508955725 : Int) * 274877906944 = (334508955725 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G003082E2AtanValue.hi = q11EdgeS002G003082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082E2_exact : edge (q11EdgeS002G003082X - 2) q11EdgeS002G003082Y = q11EdgeS002G003082E2 := by
  rw [q11EdgeS002G003082E2U_exact]
  exact q11EdgeS002G003082E2AtU_exact

end Li2Lean.P0.Q11Data
end
