/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G007.Coordinates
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
def q11EdgeS002G007082P04U : Rat := ((2065416645620519218099 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082P04LogArgument : Rat := ((4302962164592847084743788815740194329173801 : Rat) / 1576649179323759456492209704392870025000000)
def q11EdgeS002G007082P04AtanArgument : Rat := ((2065416645620519218099 : Rat) / 192396061775000000000)
theorem q11EdgeS002G007082P04U_exact : q11EdgeS002G007082X - pinnedEdge 4 = q11EdgeS002G007082P04U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 32 - (24 : Int) * 1255646916662387005000) * (1255646916662387005000 : Int) = (2065416645620519218099 : Int) * 1255646916662387005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G007082X - pinnedEdge 4) = N3.frac (2065416645620519218099) (1255646916662387005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082P04U = N3.frac (2065416645620519218099) (1255646916662387005000) := rfl
  have hInt9 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2065416645620519218099 : Int) * 1255646916662387005000 = (2065416645620519218099 : Int) * 1255646916662387005000 := rfl
  have hBridge12 : (q11EdgeS002G007082X - pinnedEdge 4) = q11EdgeS002G007082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082P04LogArgument_exact : q11EdgeS002G007082P04U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082P04LogArgument := by
  have hBridge1 : q11EdgeS002G007082P04U = N3.frac (2065416645620519218099) (1255646916662387005000) := rfl
  have hInt2 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2065416645620519218099 : Int) * (2065416645620519218099 : Int) * (1576649179323759456492209704392870025000000 : Int) = (4265945920006317468593163815740194329173801 : Int) * 1255646916662387005000 * 1255646916662387005000 := rfl
  have hBridge6 : (q11EdgeS002G007082P04U * q11EdgeS002G007082P04U) = N3.frac (4265945920006317468593163815740194329173801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04U ^ 2) = (q11EdgeS002G007082P04U * q11EdgeS002G007082P04U) := pow_two q11EdgeS002G007082P04U
  have hBridge8 : (q11EdgeS002G007082P04U ^ 2) = N3.frac (4265945920006317468593163815740194329173801) (1576649179323759456492209704392870025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt10 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38479212355000000 : Int) * (38479212355000000 : Int) * (63065967172950378259688388175714801 : Int) = (1480649783461184646025000000000000 : Int) * 251129383332477401 * 251129383332477401 := rfl
  have hBridge14 : (q11EdgeS002G007082Y * q11EdgeS002G007082Y) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G007082Y ^ 2) = (q11EdgeS002G007082Y * q11EdgeS002G007082Y) := pow_two q11EdgeS002G007082Y
  have hBridge16 : (q11EdgeS002G007082Y ^ 2) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := hBridge15.trans hBridge14
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4265945920006317468593163815740194329173801 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 1576649179323759456492209704392870025000000) * (1576649179323759456492209704392870025000000 : Int) = (4302962164592847084743788815740194329173801 : Int) * 1576649179323759456492209704392870025000000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082P04U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (4302962164592847084743788815740194329173801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082P04LogArgument = N3.frac (4302962164592847084743788815740194329173801) (1576649179323759456492209704392870025000000) := rfl
  have hInt23 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4302962164592847084743788815740194329173801 : Int) * 1576649179323759456492209704392870025000000 = (4302962164592847084743788815740194329173801 : Int) * 1576649179323759456492209704392870025000000 := rfl
  have hBridge26 : ((q11EdgeS002G007082P04U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082P04AtanArgument_exact : q11EdgeS002G007082P04U / q11EdgeS002G007082Y = q11EdgeS002G007082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G007082P04U = N3.frac (2065416645620519218099) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2065416645620519218099 : Int) * 251129383332477401 * (192396061775000000000 : Int) = (2065416645620519218099 : Int) * 1255646916662387005000 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082P04U / q11EdgeS002G007082Y) = N3.frac (2065416645620519218099) (192396061775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082P04AtanArgument = N3.frac (2065416645620519218099) (192396061775000000000) := rfl
  have hInt10 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2065416645620519218099 : Int) * 192396061775000000000 = (2065416645620519218099 : Int) * 192396061775000000000 := rfl
  have hBridge13 : (q11EdgeS002G007082P04U / q11EdgeS002G007082Y) = q11EdgeS002G007082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082P04LogK : Int := 2
def q11EdgeS002G007082P04LogDown : Rat := ((750191766801 : Rat) / 1099511627776)
def q11EdgeS002G007082P04LogUp : Rat := ((375095883401 : Rat) / 549755813888)
def q11EdgeS002G007082P04LogY : Rat := ((-349319860975 : Rat) / 1849703394577)
theorem q11EdgeS002G007082P04LogK_exact : logRed q11EdgeS002G007082P04LogArgument = q11EdgeS002G007082P04LogK := by
  have hBridge1 : q11EdgeS002G007082P04LogArgument = N3.frac (4302962164592847084743788815740194329173801) (1576649179323759456492209704392870025000000) := rfl
  have hInt2 : (1576649179323759456492209704392870025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14014922985670111488338325218600394733799 : Int) * 4302962164592847084743788815740194329173801 + (38249272024412443266238068279167754113240 : Int) * 1576649179323759456492209704392870025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082P04LogArgument.num = (4302962164592847084743788815740194329173801 : Int) ∧ q11EdgeS002G007082P04LogArgument.den = (1576649179323759456492209704392870025000000 : Nat) := N3.canonical hInt2 (-14014922985670111488338325218600394733799) (38249272024412443266238068279167754113240) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4302962164592847084743788815740194329173801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4302962164592847084743788815740194329173801 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4302962164592847084743788815740194329173801 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576649179323759456492209704392870025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576649179323759456492209704392870025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576649179323759456492209704392870025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3153298358647518912984419408785740050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4302962164592847084743788815740194329173801 : Int) * 1 * (3153298358647518912984419408785740050000000 : Int) = (4302962164592847084743788815740194329173801 : Int) * 1576649179323759456492209704392870025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082P04LogArgument / pow2z (1 : Int)) = N3.frac (4302962164592847084743788815740194329173801) (3153298358647518912984419408785740050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3153298358647518912984419408785740050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3153298358647518912984419408785740049999999 rfl
  have hInt41 : (4 : Int) * 3153298358647518912984419408785740050000000 < (4302962164592847084743788815740194329173801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295693059188465602293688812077622787521402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G007082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G007082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4302962164592847084743788815740194329173801 : Int) - (Nat.log2 1576649179323759456492209704392870025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G007082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G007082P04LogDown_exact : rdn (q11EdgeS002G007082P04LogArgument / pow2z q11EdgeS002G007082P04LogK) = q11EdgeS002G007082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G007082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P04LogArgument = N3.frac (4302962164592847084743788815740194329173801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6306596717295037825968838817571480100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4302962164592847084743788815740194329173801 : Int) * 1 * (6306596717295037825968838817571480100000000 : Int) = (4302962164592847084743788815740194329173801 : Int) * 1576649179323759456492209704392870025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P04LogArgument / pow2z q11EdgeS002G007082P04LogK) = N3.frac (4302962164592847084743788815740194329173801) (6306596717295037825968838817571480100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6306596717295037825968838817571480100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750191766801 : Int) * 6306596717295037825968838817571480100000000 ≤ (4302962164592847084743788815740194329173801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1070590179210304575744016852838142623096576 rfl
  have hInt18 : (4302962164592847084743788815740194329173801 : Int) * 1099511627776 < ((750191766801 : Int)+1) * 6306596717295037825968838817571480100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5236006538084733250224821964733337476903423 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082P04LogArgument / pow2z q11EdgeS002G007082P04LogK)) = N3.frac (750191766801) 1099511627776 := root129_rdn_cert (750191766801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P04LogDown = N3.frac (750191766801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750191766801 : Int) * 1099511627776 = (750191766801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082P04LogArgument / pow2z q11EdgeS002G007082P04LogK)) = q11EdgeS002G007082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P04LogUp_exact : rup (q11EdgeS002G007082P04LogArgument / pow2z q11EdgeS002G007082P04LogK) = q11EdgeS002G007082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G007082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P04LogArgument = N3.frac (4302962164592847084743788815740194329173801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6306596717295037825968838817571480100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4302962164592847084743788815740194329173801 : Int) * 1 * (6306596717295037825968838817571480100000000 : Int) = (4302962164592847084743788815740194329173801 : Int) * 1576649179323759456492209704392870025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P04LogArgument / pow2z q11EdgeS002G007082P04LogK) = N3.frac (4302962164592847084743788815740194329173801) (6306596717295037825968838817571480100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6306596717295037825968838817571480100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750191766802 : Int)-1) * 6306596717295037825968838817571480100000000 < (4302962164592847084743788815740194329173801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070590179210304575744016852838142623096575 rfl
  have hInt18 : (4302962164592847084743788815740194329173801 : Int) * 1099511627776 ≤ (750191766802 : Int) * 6306596717295037825968838817571480100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5236006538084733250224821964733337476903424 rfl
  have hBridge19 : (rup (q11EdgeS002G007082P04LogArgument / pow2z q11EdgeS002G007082P04LogK)) = N3.frac (750191766802) 1099511627776 := root129_rup_cert (750191766802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P04LogUp = N3.frac (375095883401) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750191766802 : Int) * 549755813888 = (375095883401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082P04LogArgument / pow2z q11EdgeS002G007082P04LogK)) = q11EdgeS002G007082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P04LogY_exact : logCoordinate q11EdgeS002G007082P04LogDown = q11EdgeS002G007082P04LogY := by
  have hBridge1 : q11EdgeS002G007082P04LogDown = N3.frac (750191766801) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750191766801 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-349319860975 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082P04LogDown - (1 : Rat)) = N3.frac (-349319860975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((750191766801 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1849703394577 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082P04LogDown + (1 : Rat)) = N3.frac (1849703394577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-349319860975 : Int) * 1099511627776 * (1849703394577 : Int) = (-349319860975 : Int) * 1099511627776 * (1849703394577 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082P04LogDown - (1 : Rat)) / (q11EdgeS002G007082P04LogDown + (1 : Rat))) = N3.frac (-349319860975) (1849703394577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082P04LogDown = ((q11EdgeS002G007082P04LogDown - (1 : Rat)) / (q11EdgeS002G007082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082P04LogDown = N3.frac (-349319860975) (1849703394577) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt23 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-349319860975 : Int) * 1849703394577 = (-349319860975 : Int) * 1849703394577 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082P04LogDown = q11EdgeS002G007082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082P04LogH0 : Rat := ((328850717001636216457446369831427678502346121119756816105031522869964158822109700570680421386857422385070570120698701714939132 : Rat) / 324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757)
def q11EdgeS002G007082P04LogH1 : Rat := ((32349122380823720792793760500054978458891960925935355120757653090865530183933882752883838935566346311 : Rat) / 94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933)
def q11EdgeS002G007082P04LogH2 : Rat := ((28482543959493492492771352248538082639941408211881169992206837189031584115552 : Rat) / 138776458526011575221076190928218772352286235213658173637342249713902560593385)
def q11EdgeS002G007082P04LogH3 : Rat := ((1191978753870196440695898988770420897860841208144559 : Rat) / 8112255282832480773636812919268874507478540332839413)
def q11EdgeS002G007082P04LogH4 : Rat := ((38733648414450786434653844 : Rat) / 338718862143058018347883971)
def q11EdgeS002G007082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P04LogP1 : Rat := ((122024365271593327950625 : Rat) / 3421402647909676953008929)
def q11EdgeS002G007082P04LogP2 : Rat := ((14889945719935231836586469743545742862437890625 : Rat) / 11705996079123348879706800749305735220026753727041)
def q11EdgeS002G007082P04LogP3 : Rat := ((1816936175403574417068622227076151526731703836109259979310879150390625 : Rat) / 40050925981532922141724730426614364315234122716784465696202669470101749089)
def q11EdgeS002G007082P04LogP4 : Rat := ((221710483542617529524781084050628824876837166084755945922225778408513621160052685699462890625 : Rat) / 137030344204451217245408919428139319717396775042222550155071811367465048220664115929950584334615681)
def q11EdgeS002G007082P04LogP5 : Rat := ((27054081028345942545011933095146422774764195415921478303887702342300088711354852434291109589257611045932769775390625 : Rat) / 468835982505083849851484061813191778749077153140311945261845047465037013673443850943719695852809343590328860885623776415649)
def q11EdgeS002G007082P04LogP6 : Rat := ((3301257065490168540515906673679726616976332382484076903641650240199714390610965122624105754229448744512996161858080904741346836090087890625 : Rat) / 1604076671978228862864990345996161388904342774246528297547639615236406113830674244284209070254996098100830461566018125941950825655891578537112329921)
theorem q11EdgeS002G007082P04LogH6_exact : hsum (q11EdgeS002G007082P04LogY ^ 2) 6 0 = q11EdgeS002G007082P04LogH6 := by
  have hBridge1 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt2 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge6 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge8 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082P04LogH5_exact : hsum (q11EdgeS002G007082P04LogY ^ 2) 5 1 = q11EdgeS002G007082P04LogH5 := by
  have hBridge1 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt2 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge6 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge8 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122024365271593327950625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3421402647909676953008929 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH6)) = q11EdgeS002G007082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P04LogY ^ 2) 5 0 q11EdgeS002G007082P04LogH6 q11EdgeS002G007082P04LogH5 q11EdgeS002G007082P04LogH6_exact hBridge32
theorem q11EdgeS002G007082P04LogH4_exact : hsum (q11EdgeS002G007082P04LogY ^ 2) 4 2 = q11EdgeS002G007082P04LogH4 := by
  have hBridge1 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt2 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge6 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge8 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P04LogH4 = N3.frac (38733648414450786434653844) (338718862143058018347883971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37635429127006446483098219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122024365271593327950625 : Int) * (1 : Int) * (37635429127006446483098219 : Int) = (122024365271593327950625 : Int) * 3421402647909676953008929 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH5) = N3.frac (122024365271593327950625) (37635429127006446483098219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37635429127006446483098219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338718862143058018347883971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37635429127006446483098219 + (122024365271593327950625 : Int) * 9) * (338718862143058018347883971 : Int) = (38733648414450786434653844 : Int) * 9 * 37635429127006446483098219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH5)) = N3.frac (38733648414450786434653844) (338718862143058018347883971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338718862143058018347883971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338718862143058018347883971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38733648414450786434653844 : Int) * 338718862143058018347883971 = (38733648414450786434653844 : Int) * 338718862143058018347883971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH5)) = q11EdgeS002G007082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P04LogY ^ 2) 4 1 q11EdgeS002G007082P04LogH5 q11EdgeS002G007082P04LogH4 q11EdgeS002G007082P04LogH5_exact hBridge32
theorem q11EdgeS002G007082P04LogH3_exact : hsum (q11EdgeS002G007082P04LogY ^ 2) 3 3 = q11EdgeS002G007082P04LogH3 := by
  have hBridge1 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt2 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge6 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge8 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P04LogH3 = N3.frac (1191978753870196440695898988770420897860841208144559) (8112255282832480773636812919268874507478540332839413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P04LogH4 = N3.frac (38733648414450786434653844) (338718862143058018347883971) := rfl
  have hInt19 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338718862143058018347883971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1158893611833211539090973274181267786782648618977059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122024365271593327950625 : Int) * (38733648414450786434653844 : Int) * (1158893611833211539090973274181267786782648618977059 : Int) = (4726448862426414514989387798450444439741798452500 : Int) * 3421402647909676953008929 * 338718862143058018347883971 := rfl
  have hBridge23 : ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH4) = N3.frac (4726448862426414514989387798450444439741798452500) (1158893611833211539090973274181267786782648618977059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1158893611833211539090973274181267786782648618977059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8112255282832480773636812919268874507478540332839413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1158893611833211539090973274181267786782648618977059 + (4726448862426414514989387798450444439741798452500 : Int) * 7) * (8112255282832480773636812919268874507478540332839413 : Int) = (1191978753870196440695898988770420897860841208144559 : Int) * 7 * 1158893611833211539090973274181267786782648618977059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH4)) = N3.frac (1191978753870196440695898988770420897860841208144559) (8112255282832480773636812919268874507478540332839413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8112255282832480773636812919268874507478540332839413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8112255282832480773636812919268874507478540332839413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1191978753870196440695898988770420897860841208144559 : Int) * 8112255282832480773636812919268874507478540332839413 = (1191978753870196440695898988770420897860841208144559 : Int) * 8112255282832480773636812919268874507478540332839413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH4)) = q11EdgeS002G007082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P04LogY ^ 2) 3 2 q11EdgeS002G007082P04LogH4 q11EdgeS002G007082P04LogH3 q11EdgeS002G007082P04LogH4_exact hBridge32
theorem q11EdgeS002G007082P04LogH2_exact : hsum (q11EdgeS002G007082P04LogY ^ 2) 2 4 = q11EdgeS002G007082P04LogH2 := by
  have hBridge1 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt2 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge6 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge8 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P04LogH2 = N3.frac (28482543959493492492771352248538082639941408211881169992206837189031584115552) (138776458526011575221076190928218772352286235213658173637342249713902560593385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P04LogH3 = N3.frac (1191978753870196440695898988770420897860841208144559) (8112255282832480773636812919268874507478540332839413) := rfl
  have hInt19 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8112255282832480773636812919268874507478540332839413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27755291705202315044215238185643754470457247042731634727468449942780512118677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122024365271593327950625 : Int) * (1191978753870196440695898988770420897860841208144559 : Int) * (27755291705202315044215238185643754470457247042731634727468449942780512118677 : Int) = (145450450858235489711222812578865633896832233829907052947677449250214399375 : Int) * 3421402647909676953008929 * 8112255282832480773636812919268874507478540332839413 := rfl
  have hBridge23 : ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH3) = N3.frac (145450450858235489711222812578865633896832233829907052947677449250214399375) (27755291705202315044215238185643754470457247042731634727468449942780512118677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27755291705202315044215238185643754470457247042731634727468449942780512118677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138776458526011575221076190928218772352286235213658173637342249713902560593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27755291705202315044215238185643754470457247042731634727468449942780512118677 + (145450450858235489711222812578865633896832233829907052947677449250214399375 : Int) * 5) * (138776458526011575221076190928218772352286235213658173637342249713902560593385 : Int) = (28482543959493492492771352248538082639941408211881169992206837189031584115552 : Int) * 5 * 27755291705202315044215238185643754470457247042731634727468449942780512118677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH3)) = N3.frac (28482543959493492492771352248538082639941408211881169992206837189031584115552) (138776458526011575221076190928218772352286235213658173637342249713902560593385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138776458526011575221076190928218772352286235213658173637342249713902560593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138776458526011575221076190928218772352286235213658173637342249713902560593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28482543959493492492771352248538082639941408211881169992206837189031584115552 : Int) * 138776458526011575221076190928218772352286235213658173637342249713902560593385 = (28482543959493492492771352248538082639941408211881169992206837189031584115552 : Int) * 138776458526011575221076190928218772352286235213658173637342249713902560593385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH3)) = q11EdgeS002G007082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P04LogY ^ 2) 2 3 q11EdgeS002G007082P04LogH3 q11EdgeS002G007082P04LogH2 q11EdgeS002G007082P04LogH3_exact hBridge32
theorem q11EdgeS002G007082P04LogH1_exact : hsum (q11EdgeS002G007082P04LogY ^ 2) 1 5 = q11EdgeS002G007082P04LogH1 := by
  have hBridge1 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt2 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge6 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge8 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P04LogH1 = N3.frac (32349122380823720792793760500054978458891960925935355120757653090865530183933882752883838935566346311) (94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P04LogH2 = N3.frac (28482543959493492492771352248538082639941408211881169992206837189031584115552) (138776458526011575221076190928218772352286235213658173637342249713902560593385) := rfl
  have hInt19 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138776458526011575221076190928218772352286235213658173637342249713902560593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122024365271593327950625 : Int) * (28482543959493492492771352248538082639941408211881169992206837189031584115552 : Int) * (94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 : Int) = (695112869595489609104300112154795604173305891181946034936064664981104044960471973065253954270124000 : Int) * 3421402647909676953008929 * 138776458526011575221076190928218772352286235213658173637342249713902560593385 := rfl
  have hBridge23 : ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH2) = N3.frac (695112869595489609104300112154795604173305891181946034936064664981104044960471973065253954270124000) (94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 + (695112869595489609104300112154795604173305891181946034936064664981104044960471973065253954270124000 : Int) * 3) * (94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 : Int) = (32349122380823720792793760500054978458891960925935355120757653090865530183933882752883838935566346311 : Int) * 3 * 94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH2)) = N3.frac (32349122380823720792793760500054978458891960925935355120757653090865530183933882752883838935566346311) (94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32349122380823720792793760500054978458891960925935355120757653090865530183933882752883838935566346311 : Int) * 94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 = (32349122380823720792793760500054978458891960925935355120757653090865530183933882752883838935566346311 : Int) * 94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH2)) = q11EdgeS002G007082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P04LogY ^ 2) 1 4 q11EdgeS002G007082P04LogH2 q11EdgeS002G007082P04LogH1 q11EdgeS002G007082P04LogH2_exact hBridge32
theorem q11EdgeS002G007082P04LogH0_exact : hsum (q11EdgeS002G007082P04LogY ^ 2) 0 6 = q11EdgeS002G007082P04LogH0 := by
  have hBridge1 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt2 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge6 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge8 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P04LogH0 = N3.frac (328850717001636216457446369831427678502346121119756816105031522869964158822109700570680421386857422385070570120698701714939132) (324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P04LogH1 = N3.frac (32349122380823720792793760500054978458891960925935355120757653090865530183933882752883838935566346311) (94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933) := rfl
  have hInt19 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122024365271593327950625 : Int) * (32349122380823720792793760500054978458891960925935355120757653090865530183933882752883838935566346311 : Int) * (324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 : Int) = (3947381125613108510367914994885775829235653993520638038572904976693508346413111866682672160860547276972669526961424658894375 : Int) * 3421402647909676953008929 * 94962028533684693551068381163700548564155965104260227257464765277653278416920232339455754943888666933 := rfl
  have hBridge23 : ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH1) = N3.frac (3947381125613108510367914994885775829235653993520638038572904976693508346413111866682672160860547276972669526961424658894375) (324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 + (3947381125613108510367914994885775829235653993520638038572904976693508346413111866682672160860547276972669526961424658894375 : Int) * 1) * (324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 : Int) = (328850717001636216457446369831427678502346121119756816105031522869964158822109700570680421386857422385070570120698701714939132 : Int) * 1 * 324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH1)) = N3.frac (328850717001636216457446369831427678502346121119756816105031522869964158822109700570680421386857422385070570120698701714939132) (324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (328850717001636216457446369831427678502346121119756816105031522869964158822109700570680421386857422385070570120698701714939132 : Int) * 324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 = (328850717001636216457446369831427678502346121119756816105031522869964158822109700570680421386857422385070570120698701714939132 : Int) * 324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P04LogY ^ 2) * q11EdgeS002G007082P04LogH1)) = q11EdgeS002G007082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P04LogY ^ 2) 0 5 q11EdgeS002G007082P04LogH1 q11EdgeS002G007082P04LogH0 q11EdgeS002G007082P04LogH1_exact hBridge32
theorem q11EdgeS002G007082P04LogP0_exact : (q11EdgeS002G007082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P04LogP0 := by
  have hBridge1 : q11EdgeS002G007082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082P04LogP1_exact : (q11EdgeS002G007082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P04LogP1 := by
  have hBridge1 : q11EdgeS002G007082P04LogP1 = N3.frac (122024365271593327950625) (3421402647909676953008929) := rfl
  have hBridge2 : q11EdgeS002G007082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt4 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge8 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge10 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122024365271593327950625 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1 * 3421402647909676953008929 := rfl
  have hBridge15 : (q11EdgeS002G007082P04LogP0 * (q11EdgeS002G007082P04LogY ^ 2)) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122024365271593327950625 : Int) * 3421402647909676953008929 = (122024365271593327950625 : Int) * 3421402647909676953008929 := rfl
  have hBridge19 : (q11EdgeS002G007082P04LogP0 * (q11EdgeS002G007082P04LogY ^ 2)) = q11EdgeS002G007082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P04LogY ^ 2) 0 q11EdgeS002G007082P04LogP0 q11EdgeS002G007082P04LogP1 q11EdgeS002G007082P04LogP0_exact hBridge19
theorem q11EdgeS002G007082P04LogP2_exact : (q11EdgeS002G007082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P04LogP2 := by
  have hBridge1 : q11EdgeS002G007082P04LogP2 = N3.frac (14889945719935231836586469743545742862437890625) (11705996079123348879706800749305735220026753727041) := rfl
  have hBridge2 : q11EdgeS002G007082P04LogP1 = N3.frac (122024365271593327950625) (3421402647909676953008929) := rfl
  have hBridge3 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt4 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge8 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge10 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge9.trans hBridge8
  have hInt11 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11705996079123348879706800749305735220026753727041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122024365271593327950625 : Int) * (122024365271593327950625 : Int) * (11705996079123348879706800749305735220026753727041 : Int) = (14889945719935231836586469743545742862437890625 : Int) * 3421402647909676953008929 * 3421402647909676953008929 := rfl
  have hBridge15 : (q11EdgeS002G007082P04LogP1 * (q11EdgeS002G007082P04LogY ^ 2)) = N3.frac (14889945719935231836586469743545742862437890625) (11705996079123348879706800749305735220026753727041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11705996079123348879706800749305735220026753727041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11705996079123348879706800749305735220026753727041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14889945719935231836586469743545742862437890625 : Int) * 11705996079123348879706800749305735220026753727041 = (14889945719935231836586469743545742862437890625 : Int) * 11705996079123348879706800749305735220026753727041 := rfl
  have hBridge19 : (q11EdgeS002G007082P04LogP1 * (q11EdgeS002G007082P04LogY ^ 2)) = q11EdgeS002G007082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P04LogY ^ 2) 1 q11EdgeS002G007082P04LogP1 q11EdgeS002G007082P04LogP2 q11EdgeS002G007082P04LogP1_exact hBridge19
theorem q11EdgeS002G007082P04LogP3_exact : (q11EdgeS002G007082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P04LogP3 := by
  have hBridge1 : q11EdgeS002G007082P04LogP3 = N3.frac (1816936175403574417068622227076151526731703836109259979310879150390625) (40050925981532922141724730426614364315234122716784465696202669470101749089) := rfl
  have hBridge2 : q11EdgeS002G007082P04LogP2 = N3.frac (14889945719935231836586469743545742862437890625) (11705996079123348879706800749305735220026753727041) := rfl
  have hBridge3 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt4 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge8 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge10 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge9.trans hBridge8
  have hInt11 : (11705996079123348879706800749305735220026753727041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40050925981532922141724730426614364315234122716784465696202669470101749089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14889945719935231836586469743545742862437890625 : Int) * (122024365271593327950625 : Int) * (40050925981532922141724730426614364315234122716784465696202669470101749089 : Int) = (1816936175403574417068622227076151526731703836109259979310879150390625 : Int) * 11705996079123348879706800749305735220026753727041 * 3421402647909676953008929 := rfl
  have hBridge15 : (q11EdgeS002G007082P04LogP2 * (q11EdgeS002G007082P04LogY ^ 2)) = N3.frac (1816936175403574417068622227076151526731703836109259979310879150390625) (40050925981532922141724730426614364315234122716784465696202669470101749089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40050925981532922141724730426614364315234122716784465696202669470101749089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40050925981532922141724730426614364315234122716784465696202669470101749089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1816936175403574417068622227076151526731703836109259979310879150390625 : Int) * 40050925981532922141724730426614364315234122716784465696202669470101749089 = (1816936175403574417068622227076151526731703836109259979310879150390625 : Int) * 40050925981532922141724730426614364315234122716784465696202669470101749089 := rfl
  have hBridge19 : (q11EdgeS002G007082P04LogP2 * (q11EdgeS002G007082P04LogY ^ 2)) = q11EdgeS002G007082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P04LogY ^ 2) 2 q11EdgeS002G007082P04LogP2 q11EdgeS002G007082P04LogP3 q11EdgeS002G007082P04LogP2_exact hBridge19
theorem q11EdgeS002G007082P04LogP4_exact : (q11EdgeS002G007082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P04LogP4 := by
  have hBridge1 : q11EdgeS002G007082P04LogP4 = N3.frac (221710483542617529524781084050628824876837166084755945922225778408513621160052685699462890625) (137030344204451217245408919428139319717396775042222550155071811367465048220664115929950584334615681) := rfl
  have hBridge2 : q11EdgeS002G007082P04LogP3 = N3.frac (1816936175403574417068622227076151526731703836109259979310879150390625) (40050925981532922141724730426614364315234122716784465696202669470101749089) := rfl
  have hBridge3 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt4 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge8 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge10 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge9.trans hBridge8
  have hInt11 : (40050925981532922141724730426614364315234122716784465696202669470101749089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137030344204451217245408919428139319717396775042222550155071811367465048220664115929950584334615681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1816936175403574417068622227076151526731703836109259979310879150390625 : Int) * (122024365271593327950625 : Int) * (137030344204451217245408919428139319717396775042222550155071811367465048220664115929950584334615681 : Int) = (221710483542617529524781084050628824876837166084755945922225778408513621160052685699462890625 : Int) * 40050925981532922141724730426614364315234122716784465696202669470101749089 * 3421402647909676953008929 := rfl
  have hBridge15 : (q11EdgeS002G007082P04LogP3 * (q11EdgeS002G007082P04LogY ^ 2)) = N3.frac (221710483542617529524781084050628824876837166084755945922225778408513621160052685699462890625) (137030344204451217245408919428139319717396775042222550155071811367465048220664115929950584334615681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137030344204451217245408919428139319717396775042222550155071811367465048220664115929950584334615681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137030344204451217245408919428139319717396775042222550155071811367465048220664115929950584334615681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (221710483542617529524781084050628824876837166084755945922225778408513621160052685699462890625 : Int) * 137030344204451217245408919428139319717396775042222550155071811367465048220664115929950584334615681 = (221710483542617529524781084050628824876837166084755945922225778408513621160052685699462890625 : Int) * 137030344204451217245408919428139319717396775042222550155071811367465048220664115929950584334615681 := rfl
  have hBridge19 : (q11EdgeS002G007082P04LogP3 * (q11EdgeS002G007082P04LogY ^ 2)) = q11EdgeS002G007082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P04LogY ^ 2) 3 q11EdgeS002G007082P04LogP3 q11EdgeS002G007082P04LogP4 q11EdgeS002G007082P04LogP3_exact hBridge19
theorem q11EdgeS002G007082P04LogP5_exact : (q11EdgeS002G007082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P04LogP5 := by
  have hBridge1 : q11EdgeS002G007082P04LogP5 = N3.frac (27054081028345942545011933095146422774764195415921478303887702342300088711354852434291109589257611045932769775390625) (468835982505083849851484061813191778749077153140311945261845047465037013673443850943719695852809343590328860885623776415649) := rfl
  have hBridge2 : q11EdgeS002G007082P04LogP4 = N3.frac (221710483542617529524781084050628824876837166084755945922225778408513621160052685699462890625) (137030344204451217245408919428139319717396775042222550155071811367465048220664115929950584334615681) := rfl
  have hBridge3 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt4 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge8 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge10 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge9.trans hBridge8
  have hInt11 : (137030344204451217245408919428139319717396775042222550155071811367465048220664115929950584334615681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (468835982505083849851484061813191778749077153140311945261845047465037013673443850943719695852809343590328860885623776415649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (221710483542617529524781084050628824876837166084755945922225778408513621160052685699462890625 : Int) * (122024365271593327950625 : Int) * (468835982505083849851484061813191778749077153140311945261845047465037013673443850943719695852809343590328860885623776415649 : Int) = (27054081028345942545011933095146422774764195415921478303887702342300088711354852434291109589257611045932769775390625 : Int) * 137030344204451217245408919428139319717396775042222550155071811367465048220664115929950584334615681 * 3421402647909676953008929 := rfl
  have hBridge15 : (q11EdgeS002G007082P04LogP4 * (q11EdgeS002G007082P04LogY ^ 2)) = N3.frac (27054081028345942545011933095146422774764195415921478303887702342300088711354852434291109589257611045932769775390625) (468835982505083849851484061813191778749077153140311945261845047465037013673443850943719695852809343590328860885623776415649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (468835982505083849851484061813191778749077153140311945261845047465037013673443850943719695852809343590328860885623776415649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468835982505083849851484061813191778749077153140311945261845047465037013673443850943719695852809343590328860885623776415649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27054081028345942545011933095146422774764195415921478303887702342300088711354852434291109589257611045932769775390625 : Int) * 468835982505083849851484061813191778749077153140311945261845047465037013673443850943719695852809343590328860885623776415649 = (27054081028345942545011933095146422774764195415921478303887702342300088711354852434291109589257611045932769775390625 : Int) * 468835982505083849851484061813191778749077153140311945261845047465037013673443850943719695852809343590328860885623776415649 := rfl
  have hBridge19 : (q11EdgeS002G007082P04LogP4 * (q11EdgeS002G007082P04LogY ^ 2)) = q11EdgeS002G007082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P04LogY ^ 2) 4 q11EdgeS002G007082P04LogP4 q11EdgeS002G007082P04LogP5 q11EdgeS002G007082P04LogP4_exact hBridge19
theorem q11EdgeS002G007082P04LogP6_exact : (q11EdgeS002G007082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P04LogP6 := by
  have hBridge1 : q11EdgeS002G007082P04LogP6 = N3.frac (3301257065490168540515906673679726616976332382484076903641650240199714390610965122624105754229448744512996161858080904741346836090087890625) (1604076671978228862864990345996161388904342774246528297547639615236406113830674244284209070254996098100830461566018125941950825655891578537112329921) := rfl
  have hBridge2 : q11EdgeS002G007082P04LogP5 = N3.frac (27054081028345942545011933095146422774764195415921478303887702342300088711354852434291109589257611045932769775390625) (468835982505083849851484061813191778749077153140311945261845047465037013673443850943719695852809343590328860885623776415649) := rfl
  have hBridge3 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hInt4 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge8 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge10 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge9.trans hBridge8
  have hInt11 : (468835982505083849851484061813191778749077153140311945261845047465037013673443850943719695852809343590328860885623776415649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1604076671978228862864990345996161388904342774246528297547639615236406113830674244284209070254996098100830461566018125941950825655891578537112329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27054081028345942545011933095146422774764195415921478303887702342300088711354852434291109589257611045932769775390625 : Int) * (122024365271593327950625 : Int) * (1604076671978228862864990345996161388904342774246528297547639615236406113830674244284209070254996098100830461566018125941950825655891578537112329921 : Int) = (3301257065490168540515906673679726616976332382484076903641650240199714390610965122624105754229448744512996161858080904741346836090087890625 : Int) * 468835982505083849851484061813191778749077153140311945261845047465037013673443850943719695852809343590328860885623776415649 * 3421402647909676953008929 := rfl
  have hBridge15 : (q11EdgeS002G007082P04LogP5 * (q11EdgeS002G007082P04LogY ^ 2)) = N3.frac (3301257065490168540515906673679726616976332382484076903641650240199714390610965122624105754229448744512996161858080904741346836090087890625) (1604076671978228862864990345996161388904342774246528297547639615236406113830674244284209070254996098100830461566018125941950825655891578537112329921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1604076671978228862864990345996161388904342774246528297547639615236406113830674244284209070254996098100830461566018125941950825655891578537112329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1604076671978228862864990345996161388904342774246528297547639615236406113830674244284209070254996098100830461566018125941950825655891578537112329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3301257065490168540515906673679726616976332382484076903641650240199714390610965122624105754229448744512996161858080904741346836090087890625 : Int) * 1604076671978228862864990345996161388904342774246528297547639615236406113830674244284209070254996098100830461566018125941950825655891578537112329921 = (3301257065490168540515906673679726616976332382484076903641650240199714390610965122624105754229448744512996161858080904741346836090087890625 : Int) * 1604076671978228862864990345996161388904342774246528297547639615236406113830674244284209070254996098100830461566018125941950825655891578537112329921 := rfl
  have hBridge19 : (q11EdgeS002G007082P04LogP5 * (q11EdgeS002G007082P04LogY ^ 2)) = q11EdgeS002G007082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P04LogY ^ 2) 5 q11EdgeS002G007082P04LogP5 q11EdgeS002G007082P04LogP6 q11EdgeS002G007082P04LogP5_exact hBridge19
def q11EdgeS002G007082P04LogPositive : QI := ⟨((1103911695013 : Rat) / 1099511627776), ((275977924197 : Rat) / 274877906944)⟩
theorem q11EdgeS002G007082P04LogPositive_exact : logPos q11EdgeS002G007082P04LogArgument q11EdgeS002G007082P04LogK = q11EdgeS002G007082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082P04LogArgument q11EdgeS002G007082P04LogK q11EdgeS002G007082P04LogDown q11EdgeS002G007082P04LogUp q11EdgeS002G007082P04LogY q11EdgeS002G007082P04LogH0 q11EdgeS002G007082P04LogP6 q11EdgeS002G007082P04LogPositive
    q11EdgeS002G007082P04LogDown_exact q11EdgeS002G007082P04LogUp_exact q11EdgeS002G007082P04LogY_exact q11EdgeS002G007082P04LogH0_exact q11EdgeS002G007082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P04LogDown = N3.frac (750191766801) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082P04LogUp = N3.frac (375095883401) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G007082P04LogY = N3.frac (-349319860975) (1849703394577) := rfl
  have hBridge7 : q11EdgeS002G007082P04LogH0 = N3.frac (328850717001636216457446369831427678502346121119756816105031522869964158822109700570680421386857422385070570120698701714939132) (324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757) := rfl
  have hBridge8 : q11EdgeS002G007082P04LogP6 = N3.frac (3301257065490168540515906673679726616976332382484076903641650240199714390610965122624105754229448744512996161858080904741346836090087890625) (1604076671978228862864990345996161388904342774246528297547639615236406113830674244284209070254996098100830461566018125941950825655891578537112329921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (750191766801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750191766800 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1849703394577 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849703394576 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-349319860975 : Int) * 1 < (0 : Int) * 1849703394577 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349319860974 rfl
  have hBridge16 : q11EdgeS002G007082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G007082P04LogY) = N3.frac (349319860975) (1849703394577) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-349319860975) (1849703394577))
  have hInt18 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-349319860975 : Int) * (328850717001636216457446369831427678502346121119756816105031522869964158822109700570680421386857422385070570120698701714939132 : Int) * (600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789 : Int) = (-114874086744540631980440172913032750840206543240883962327618252566928412962972180359548962960011451479699704470126459452925531670827173700 : Int) * 1849703394577 * 324903335876023107947078454836541902673110467126236178066458617893270650475696588703997749225996875108097900593737277056044757 := rfl
  have hBridge22 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogH0) = N3.frac (-114874086744540631980440172913032750840206543240883962327618252566928412962972180359548962960011451479699704470126459452925531670827173700) (600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-114874086744540631980440172913032750840206543240883962327618252566928412962972180359548962960011451479699704470126459452925531670827173700 : Int) * (600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789 : Int) = (-229748173489081263960880345826065501680413086481767924655236505133856825925944360719097925920022902959399408940252918905851063341654347400 : Int) * 1 * 600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogH0)) = N3.frac (-229748173489081263960880345826065501680413086481767924655236505133856825925944360719097925920022902959399408940252918905851063341654347400) (600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1604076671978228862864990345996161388904342774246528297547639615236406113830674244284209070254996098100830461566018125941950825655891578537112329921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2967066065319906861481571260639433461667901892260984965431157700676622559106354818641185656808239361650995807581429458943938347865310555319563672430035266238417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (349319860975 : Int) * (3301257065490168540515906673679726616976332382484076903641650240199714390610965122624105754229448744512996161858080904741346836090087890625 : Int) * (2967066065319906861481571260639433461667901892260984965431157700676622559106354818641185656808239361650995807581429458943938347865310555319563672430035266238417 : Int) = (1153194659159762144802335174025876793518179502714728269131309733126139587162929181945626449251128553684168113340973419324549495117245614528656005859375 : Int) * 1849703394577 * 1604076671978228862864990345996161388904342774246528297547639615236406113830674244284209070254996098100830461566018125941950825655891578537112329921 := rfl
  have hBridge32 : ((-q11EdgeS002G007082P04LogY) * q11EdgeS002G007082P04LogP6) = N3.frac (1153194659159762144802335174025876793518179502714728269131309733126139587162929181945626449251128553684168113340973419324549495117245614528656005859375) (2967066065319906861481571260639433461667901892260984965431157700676622559106354818641185656808239361650995807581429458943938347865310555319563672430035266238417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1849703394577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-349319860975 : Int) * (-349319860975 : Int) * (3421402647909676953008929 : Int) = (122024365271593327950625 : Int) * 1849703394577 * 1849703394577 := rfl
  have hBridge37 : (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) = N3.frac (122024365271593327950625) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G007082P04LogY ^ 2) = (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogY) := pow_two q11EdgeS002G007082P04LogY
  have hBridge39 : (q11EdgeS002G007082P04LogY ^ 2) = N3.frac (122024365271593327950625) (3421402647909676953008929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3421402647909676953008929 - (122024365271593327950625 : Int) * 1) * (3421402647909676953008929 : Int) = (3299378282638083625058304 : Int) * 1 * 3421402647909676953008929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G007082P04LogY ^ 2)) = N3.frac (3299378282638083625058304) (3421402647909676953008929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2967066065319906861481571260639433461667901892260984965431157700676622559106354818641185656808239361650995807581429458943938347865310555319563672430035266238417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3421402647909676953008929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2861245619556019813523578523258002582862640369232602973226941222877939761107582208426758062018398508290210577426601845607146528171199958363939282656010061217792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3299378282638083625058304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1153194659159762144802335174025876793518179502714728269131309733126139587162929181945626449251128553684168113340973419324549495117245614528656005859375 : Int) * 3421402647909676953008929 * (2861245619556019813523578523258002582862640369232602973226941222877939761107582208426758062018398508290210577426601845607146528171199958363939282656010061217792 : Int) = (1153194659159762144802335174025876793518179502714728269131309733126139587162929181945626449251128553684168113340973419324549495117245614528656005859375 : Int) * 2967066065319906861481571260639433461667901892260984965431157700676622559106354818641185656808239361650995807581429458943938347865310555319563672430035266238417 * (3299378282638083625058304 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G007082P04LogY) * q11EdgeS002G007082P04LogP6) / ((1 : Rat) - (q11EdgeS002G007082P04LogY ^ 2))) = N3.frac (1153194659159762144802335174025876793518179502714728269131309733126139587162929181945626449251128553684168113340973419324549495117245614528656005859375) (2861245619556019813523578523258002582862640369232602973226941222877939761107582208426758062018398508290210577426601845607146528171199958363939282656010061217792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2861245619556019813523578523258002582862640369232602973226941222877939761107582208426758062018398508290210577426601845607146528171199958363939282656010061217792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1430622809778009906761789261629001291431320184616301486613470611438969880553791104213379031009199254145105288713300922803573264085599979181969641328005030608896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1153194659159762144802335174025876793518179502714728269131309733126139587162929181945626449251128553684168113340973419324549495117245614528656005859375 : Int) * (1430622809778009906761789261629001291431320184616301486613470611438969880553791104213379031009199254145105288713300922803573264085599979181969641328005030608896 : Int) = (1153194659159762144802335174025876793518179502714728269131309733126139587162929181945626449251128553684168113340973419324549495117245614528656005859375 : Int) * 1 * 2861245619556019813523578523258002582862640369232602973226941222877939761107582208426758062018398508290210577426601845607146528171199958363939282656010061217792 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G007082P04LogY) * q11EdgeS002G007082P04LogP6) / ((1 : Rat) - (q11EdgeS002G007082P04LogY ^ 2)))) = N3.frac (1153194659159762144802335174025876793518179502714728269131309733126139587162929181945626449251128553684168113340973419324549495117245614528656005859375) (1430622809778009906761789261629001291431320184616301486613470611438969880553791104213379031009199254145105288713300922803573264085599979181969641328005030608896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G007082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G007082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G007082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G007082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((375095883401 : Int) * 1099511627776 - (750191766801 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G007082P04LogUp - q11EdgeS002G007082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750191766801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (750191766801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (750191766801 : Int) = (1 : Int) * 1099511627776 * (750191766801 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G007082P04LogUp - q11EdgeS002G007082P04LogDown) / q11EdgeS002G007082P04LogDown) = N3.frac (1) (750191766801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1430622809778009906761789261629001291431320184616301486613470611438969880553791104213379031009199254145105288713300922803573264085599979181969641328005030608896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-229748173489081263960880345826065501680413086481767924655236505133856825925944360719097925920022902959399408940252918905851063341654347400 : Int) * 1430622809778009906761789261629001291431320184616301486613470611438969880553791104213379031009199254145105288713300922803573264085599979181969641328005030608896 - (1153194659159762144802335174025876793518179502714728269131309733126139587162929181945626449251128553684168113340973419324549495117245614528656005859375 : Int) * 600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789) * (330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976 : Int) = (-126337689280661538571917558608342366703929890104242361177335470332532864329597702469655065533857094156216012083926989888210029058502547730996624736631727365317225 : Int) * 600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789 * 1430622809778009906761789261629001291431320184616301486613470611438969880553791104213379031009199254145105288713300922803573264085599979181969641328005030608896 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P04LogY) * q11EdgeS002G007082P04LogP6) / ((1 : Rat) - (q11EdgeS002G007082P04LogY ^ 2))))) = N3.frac (-126337689280661538571917558608342366703929890104242361177335470332532864329597702469655065533857094156216012083926989888210029058502547730996624736631727365317225) (330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G007082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (157582220582351822119700107305669449959104043315108129218917708989335080341303703819890287477076066831359539839159256538212501527678296657102101872810917888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-126337689280661538571917558608342366703929890104242361177335470332532864329597702469655065533857094156216012083926989888210029058502547730996624736631727365317225 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976) * (157582220582351822119700107305669449959104043315108129218917708989335080341303703819890287477076066831359539839159256538212501527678296657102101872810917888000000000000000000000 : Int) = (158212839075525041517794455302461633973235231146984515212250399668529758827263505686322638145825509717832504797208980276406174195773532705858206738149658412884827914137268974467 : Int) * 330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P04LogY) * q11EdgeS002G007082P04LogP6) / ((1 : Rat) - (q11EdgeS002G007082P04LogY ^ 2))))) + ((q11EdgeS002G007082P04LogK : Rat) * L2.lo)) = N3.frac (158212839075525041517794455302461633973235231146984515212250399668529758827263505686322638145825509717832504797208980276406174195773532705858206738149658412884827914137268974467) (157582220582351822119700107305669449959104043315108129218917708989335080341303703819890287477076066831359539839159256538212501527678296657102101872810917888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1430622809778009906761789261629001291431320184616301486613470611438969880553791104213379031009199254145105288713300922803573264085599979181969641328005030608896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-229748173489081263960880345826065501680413086481767924655236505133856825925944360719097925920022902959399408940252918905851063341654347400 : Int) * 1430622809778009906761789261629001291431320184616301486613470611438969880553791104213379031009199254145105288713300922803573264085599979181969641328005030608896 + (1153194659159762144802335174025876793518179502714728269131309733126139587162929181945626449251128553684168113340973419324549495117245614528656005859375 : Int) * 600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789) * (330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976 : Int) = (-126337688747885606040107447709663516303974811498843430923131009993867767625321213200381783474977674602194620281841321524680309330560680986829150824392652658285975 : Int) * 600974803279271130792604723580891541038354781422709224546955137822078474469900859964483629793893994224243000549882945157470724100143082789 * 1430622809778009906761789261629001291431320184616301486613470611438969880553791104213379031009199254145105288713300922803573264085599979181969641328005030608896 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P04LogY) * q11EdgeS002G007082P04LogP6) / ((1 : Rat) - (q11EdgeS002G007082P04LogY ^ 2))))) = N3.frac (-126337688747885606040107447709663516303974811498843430923131009993867767625321213200381783474977674602194620281841321524680309330560680986829150824392652658285975) (330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750191766801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-126337688747885606040107447709663516303974811498843430923131009993867767625321213200381783474977674602194620281841321524680309330560680986829150824392652658285975 : Int) * 750191766801 + (1 : Int) * 330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976) * (330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976 : Int) = (-126337688747445086850636812520505768959516563105579170542483626190792065398833746582424442439473080185299960710524596348749658490483113271827541681864759244987799 : Int) * 330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976 * 750191766801 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P04LogY) * q11EdgeS002G007082P04LogP6) / ((1 : Rat) - (q11EdgeS002G007082P04LogY ^ 2))))) + ((q11EdgeS002G007082P04LogUp - q11EdgeS002G007082P04LogDown) / q11EdgeS002G007082P04LogDown)) = N3.frac (-126337688747445086850636812520505768959516563105579170542483626190792065398833746582424442439473080185299960710524596348749658490483113271827541681864759244987799) (330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G007082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (157582220582351822119700107305669449959104043315108129218917708989335080341303703819890287477076066831359539839159256538212501527678296657102101872810917888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-126337688747445086850636812520505768959516563105579170542483626190792065398833746582424442439473080185299960710524596348749658490483113271827541681864759244987799 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976) * (157582220582351822119700107305669449959104043315108129218917708989335080341303703819890287477076066831359539839159256538212501527678296657102101872810917888000000000000000000000 : Int) = (158212839329782459064038930584155110803401701501797036780307037464470887661787364381217155652997076424042942803480649471045098418435971806841031971024774432473058034936113466493 : Int) * 330473869058720288461973319436299298320634962646365643407711711242402042407925745073290556163125027707519321692772513167625424003773595191034987146769162070654976 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P04LogY) * q11EdgeS002G007082P04LogP6) / ((1 : Rat) - (q11EdgeS002G007082P04LogY ^ 2))))) + ((q11EdgeS002G007082P04LogUp - q11EdgeS002G007082P04LogDown) / q11EdgeS002G007082P04LogDown)) + ((q11EdgeS002G007082P04LogK : Rat) * L2.hi)) = N3.frac (158212839329782459064038930584155110803401701501797036780307037464470887661787364381217155652997076424042942803480649471045098418435971806841031971024774432473058034936113466493) (157582220582351822119700107305669449959104043315108129218917708989335080341303703819890287477076066831359539839159256538212501527678296657102101872810917888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (157582220582351822119700107305669449959104043315108129218917708989335080341303703819890287477076066831359539839159256538212501527678296657102101872810917888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1103911695013 : Int) * 157582220582351822119700107305669449959104043315108129218917708989335080341303703819890287477076066831359539839159256538212501527678296657102101872810917888000000000000000000000 ≤ (158212839075525041517794455302461633973235231146984515212250399668529758827263505686322638145825509717832504797208980276406174195773532705858206738149658412884827914137268974467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16421491012951183957318580654643428569773237456791199872170289470095706818825814720348332177546157028578407409365830725364247561897778691560215254927739342711372823353351995392 rfl
  have hInt115 : (158212839075525041517794455302461633973235231146984515212250399668529758827263505686322638145825509717832504797208980276406174195773532705858206738149658412884827914137268974467 : Int) * 1099511627776 < ((1103911695013 : Int)+1) * 157582220582351822119700107305669449959104043315108129218917708989335080341303703819890287477076066831359539839159256538212501527678296657102101872810917888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141160729569400638162381526651026021389330805858316929346747419519239373522477889099541955299529909802781132429793425812848253965780517965541886617883178545288627176646648004607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P04LogY) * q11EdgeS002G007082P04LogP6) / ((1 : Rat) - (q11EdgeS002G007082P04LogY ^ 2))))) + ((q11EdgeS002G007082P04LogK : Rat) * L2.lo))) = N3.frac (1103911695013) 1099511627776 := root129_rdn_cert (1103911695013 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (157582220582351822119700107305669449959104043315108129218917708989335080341303703819890287477076066831359539839159256538212501527678296657102101872810917888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1103911696788 : Int)-1) * 157582220582351822119700107305669449959104043315108129218917708989335080341303703819890287477076066831359539839159256538212501527678296657102101872810917888000000000000000000000 < (158212839329782459064038930584155110803401701501797036780307037464470887661787364381217155652997076424042942803480649471045098418435971806841031971024774432473058034936113466493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24549218314185516231119063814315721995564261056031753489030033103920800878137123163317410694209058874453825810883276565480421956695722210276576110668207401121993710752464109567 rfl
  have hInt119 : (158212839329782459064038930584155110803401701501797036780307037464470887661787364381217155652997076424042942803480649471045098418435971806841031971024774432473058034936113466493 : Int) * 1099511627776 ≤ (1103911696788 : Int) * 157582220582351822119700107305669449959104043315108129218917708989335080341303703819890287477076066831359539839159256538212501527678296657102101872810917888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133033002268166305888581043491353727963539782259076375729887675885414279463166580656572876782867007956905714028275979972732079570982574446825525762142710486878006289247535890432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P04LogY) * q11EdgeS002G007082P04LogP6) / ((1 : Rat) - (q11EdgeS002G007082P04LogY ^ 2))))) + ((q11EdgeS002G007082P04LogUp - q11EdgeS002G007082P04LogDown) / q11EdgeS002G007082P04LogDown)) + ((q11EdgeS002G007082P04LogK : Rat) * L2.hi))) = N3.frac (1103911696788) 1099511627776 := root129_rup_cert (1103911696788 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G007082P04LogPositive.lo = N3.frac (1103911695013) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G007082P04LogPositive.hi = N3.frac (275977924197) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1103911695013 : Int) * 1099511627776 = (1103911695013 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P04LogY) * q11EdgeS002G007082P04LogP6) / ((1 : Rat) - (q11EdgeS002G007082P04LogY ^ 2))))) + ((q11EdgeS002G007082P04LogK : Rat) * L2.lo))) = q11EdgeS002G007082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1103911696788 : Int) * 274877906944 = (275977924197 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G007082P04LogY * q11EdgeS002G007082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P04LogY) * q11EdgeS002G007082P04LogP6) / ((1 : Rat) - (q11EdgeS002G007082P04LogY ^ 2))))) + ((q11EdgeS002G007082P04LogUp - q11EdgeS002G007082P04LogDown) / q11EdgeS002G007082P04LogDown)) + ((q11EdgeS002G007082P04LogK : Rat) * L2.hi))) = q11EdgeS002G007082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G007082P04LogValue : QI := ⟨((1103911695013 : Rat) / 1099511627776), ((275977924197 : Rat) / 274877906944)⟩
theorem q11EdgeS002G007082P04LogValue_exact : logI q11EdgeS002G007082P04LogArgument = q11EdgeS002G007082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082P04LogArgument q11EdgeS002G007082P04LogK q11EdgeS002G007082P04LogPositive q11EdgeS002G007082P04LogValue q11EdgeS002G007082P04LogK_exact q11EdgeS002G007082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P04LogArgument = N3.frac (4302962164592847084743788815740194329173801) (1576649179323759456492209704392870025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt7 : (0 : Int) * 1576649179323759456492209704392870025000000 < (4302962164592847084743788815740194329173801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4302962164592847084743788815740194329173800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P04LogPositive.lo = N3.frac (1103911695013) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G007082P04LogPositive.hi = N3.frac (275977924197) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G007082P04LogValue.lo = N3.frac (1103911695013) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G007082P04LogValue.hi = N3.frac (275977924197) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1103911695013 : Int) * 1099511627776 = (1103911695013 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G007082P04LogPositive.lo = q11EdgeS002G007082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (275977924197 : Int) * 274877906944 = (275977924197 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G007082P04LogPositive.hi = q11EdgeS002G007082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082P04AtanMagnitude : Rat := ((2065416645620519218099 : Rat) / 192396061775000000000)
def q11EdgeS002G007082P04AtanReduced : Rat := ((192396061775000000000 : Rat) / 2065416645620519218099)
def q11EdgeS002G007082P04AtanRatio : Rat := ((192396061775000000000 : Rat) / 2065416645620519218099)
def q11EdgeS002G007082P04AtanDown : Rat := ((25605209911 : Rat) / 274877906944)
def q11EdgeS002G007082P04AtanUp : Rat := ((102420839645 : Rat) / 1099511627776)
def q11EdgeS002G007082P04AtanIndex : Nat := 0
theorem q11EdgeS002G007082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082P04AtanArgument = q11EdgeS002G007082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082P04AtanArgument = N3.frac (2065416645620519218099) (192396061775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (0 : Int) * 192396061775000000000 ≤ (2065416645620519218099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2065416645620519218099 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082P04AtanMagnitude = N3.frac (2065416645620519218099) (192396061775000000000) := rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2065416645620519218099 : Int) * 192396061775000000000 = (2065416645620519218099 : Int) * 192396061775000000000 := rfl
  have hBridge11 : q11EdgeS002G007082P04AtanArgument = q11EdgeS002G007082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082P04AtanMagnitude = q11EdgeS002G007082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G007082P04AtanMagnitude = N3.frac (2065416645620519218099) (192396061775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (1 : Int) * 192396061775000000000 < (2065416645620519218099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1873020583845519218098 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2065416645620519218099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2065416645620519218099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192396061775000000000 * (2065416645620519218099 : Int) = (192396061775000000000 : Int) * 1 * (2065416645620519218099 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082P04AtanMagnitude) = N3.frac (192396061775000000000) (2065416645620519218099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082P04AtanReduced = N3.frac (192396061775000000000) (2065416645620519218099) := rfl
  have hInt14 : (2065416645620519218099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2065416645620519218099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192396061775000000000 : Int) * 2065416645620519218099 = (192396061775000000000 : Int) * 2065416645620519218099 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082P04AtanMagnitude) = q11EdgeS002G007082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082P04AtanIndex_exact : atIdx q11EdgeS002G007082P04AtanReduced = q11EdgeS002G007082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G007082P04AtanReduced = N3.frac (192396061775000000000) (2065416645620519218099) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2065416645620519218099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2065416645620519218098 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (192396061775000000000 : Int) * 8 < (1 : Int) * 2065416645620519218099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 526248151420519218098 rfl
  have hBridge13 : q11EdgeS002G007082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082P04AtanIndex]
theorem q11EdgeS002G007082P04AtanRatio_exact : (q11EdgeS002G007082P04AtanReduced - (q11EdgeS002G007082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082P04AtanReduced * ((q11EdgeS002G007082P04AtanIndex : Rat) / 4)) = q11EdgeS002G007082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G007082P04AtanReduced = N3.frac (192396061775000000000) (2065416645620519218099) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2065416645620519218099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2065416645620519218099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192396061775000000000 : Int) * 1 - (0 : Int) * 2065416645620519218099) * (2065416645620519218099 : Int) = (192396061775000000000 : Int) * 2065416645620519218099 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082P04AtanReduced - ((q11EdgeS002G007082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (192396061775000000000) (2065416645620519218099) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2065416645620519218099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192396061775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2065416645620519218099 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082P04AtanReduced * ((q11EdgeS002G007082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082P04AtanReduced * ((q11EdgeS002G007082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2065416645620519218099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2065416645620519218099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (192396061775000000000 : Int) * 1 * (2065416645620519218099 : Int) = (192396061775000000000 : Int) * 2065416645620519218099 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P04AtanReduced - ((q11EdgeS002G007082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P04AtanReduced * ((q11EdgeS002G007082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (192396061775000000000) (2065416645620519218099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082P04AtanRatio = N3.frac (192396061775000000000) (2065416645620519218099) := rfl
  have hInt35 : (2065416645620519218099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2065416645620519218099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (192396061775000000000 : Int) * 2065416645620519218099 = (192396061775000000000 : Int) * 2065416645620519218099 := rfl
  have hBridge38 : ((q11EdgeS002G007082P04AtanReduced - ((q11EdgeS002G007082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P04AtanReduced * ((q11EdgeS002G007082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082P04AtanDown_exact : rdn q11EdgeS002G007082P04AtanRatio = q11EdgeS002G007082P04AtanDown := by
  have hBridge1 : q11EdgeS002G007082P04AtanRatio = N3.frac (192396061775000000000) (2065416645620519218099) := rfl
  have hInt2 : 0 < (2065416645620519218099 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102420839644 : Int) * 2065416645620519218099 ≤ (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 774528149462058483244 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 < ((102420839644 : Int)+1) * 2065416645620519218099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1290888496158460734854 rfl
  have hBridge5 : (rdn q11EdgeS002G007082P04AtanRatio) = N3.frac (102420839644) 1099511627776 := root129_rdn_cert (102420839644 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102420839644 : Int) * 274877906944 = (25605209911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082P04AtanRatio) = q11EdgeS002G007082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082P04AtanUp_exact : rup q11EdgeS002G007082P04AtanRatio = q11EdgeS002G007082P04AtanUp := by
  have hBridge1 : q11EdgeS002G007082P04AtanRatio = N3.frac (192396061775000000000) (2065416645620519218099) := rfl
  have hInt2 : 0 < (2065416645620519218099 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102420839645 : Int)-1) * 2065416645620519218099 < (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 774528149462058483243 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 ≤ (102420839645 : Int) * 2065416645620519218099 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1290888496158460734855 rfl
  have hBridge5 : (rup q11EdgeS002G007082P04AtanRatio) = N3.frac (102420839645) 1099511627776 := root129_rup_cert (102420839645 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P04AtanUp = N3.frac (102420839645) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102420839645 : Int) * 1099511627776 = (102420839645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082P04AtanRatio) = q11EdgeS002G007082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082P04AtanH0 : Rat := ((8508443977812891224733312135072928336647047008113249489881450035427655302269336187965333209571778409199110962375521813 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G007082P04AtanH1 : Rat := ((37449643677652392057279513212564824716945971308184342039619535294378924892647389870335730740987 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G007082P04AtanH2 : Rat := ((297091535243959504172534273192343137778767130042882012285850203435174133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G007082P04AtanH3 : Rat := ((561402759235343190685176898040660614966655132575 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G007082P04AtanH4 : Rat := ((825235860013780203959207 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G007082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P04AtanP1 : Rat := ((655626774586372627921 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G007082P04AtanP2 : Rat := ((429846467554530265155327972482979508782241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G007082P04AtanP3 : Rat := ((281818853090122549611661061458835225730490805329170353705550961 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G007082P04AtanP4 : Rat := ((184767985669107839950685685369402267476808981409939097514402574194038811246756982081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G007082P04AtanP5 : Rat := ((121138838491058293877440806646147643310038781521376974392520402654216632424991914447169618665691077283601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G007082P04AtanP6 : Rat := ((79421865957032076130109905478689209402287044102419593039963352234407199284903316071751218308160880697464737281520624568023521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G007082P04AtanH6_exact : hsum (-q11EdgeS002G007082P04AtanDown ^ 2) 6 0 = q11EdgeS002G007082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge8 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (-655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082P04AtanH5_exact : hsum (-q11EdgeS002G007082P04AtanDown ^ 2) 5 1 = q11EdgeS002G007082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge8 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (-655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-655626774586372627921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH6)) = q11EdgeS002G007082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P04AtanDown ^ 2) 5 0 q11EdgeS002G007082P04AtanH6 q11EdgeS002G007082P04AtanH5 q11EdgeS002G007082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0708b77227ea02c3 : q11EdgeS002G007082P04AtanH4 = N3.frac (825235860013780203959207) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanH4_exact : hsum (-q11EdgeS002G007082P04AtanDown ^ 2) 4 2 = q11EdgeS002G007082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge8 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (-655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P04AtanH4 = N3.frac (825235860013780203959207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0708b77227ea02c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-655626774586372627921 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-655626774586372627921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH5) = N3.frac (-655626774586372627921) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-655626774586372627921 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825235860013780203959207 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH5)) = N3.frac (825235860013780203959207) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825235860013780203959207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825235860013780203959207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH5)) = q11EdgeS002G007082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P04AtanDown ^ 2) 4 1 q11EdgeS002G007082P04AtanH5 q11EdgeS002G007082P04AtanH4 q11EdgeS002G007082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5267eb7fb2886bf4 : q11EdgeS002G007082P04AtanH3 = N3.frac (561402759235343190685176898040660614966655132575) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanH3_exact : hsum (-q11EdgeS002G007082P04AtanDown ^ 2) 3 3 = q11EdgeS002G007082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge8 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (-655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P04AtanH3 = N3.frac (561402759235343190685176898040660614966655132575) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5267eb7fb2886bf4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P04AtanH4 = N3.frac (825235860013780203959207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0708b77227ea02c3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-655626774586372627921 : Int) * (825235860013780203959207 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-541046725173846030557763694477065577273218647 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH4) = N3.frac (-541046725173846030557763694477065577273218647) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-541046725173846030557763694477065577273218647 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561402759235343190685176898040660614966655132575 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH4)) = N3.frac (561402759235343190685176898040660614966655132575) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561402759235343190685176898040660614966655132575 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561402759235343190685176898040660614966655132575 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH4)) = q11EdgeS002G007082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P04AtanDown ^ 2) 3 2 q11EdgeS002G007082P04AtanH4 q11EdgeS002G007082P04AtanH3 q11EdgeS002G007082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b83c682103253a9f : q11EdgeS002G007082P04AtanH2 = N3.frac (297091535243959504172534273192343137778767130042882012285850203435174133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanH2_exact : hsum (-q11EdgeS002G007082P04AtanDown ^ 2) 2 4 = q11EdgeS002G007082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge8 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (-655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P04AtanH2 = N3.frac (297091535243959504172534273192343137778767130042882012285850203435174133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b83c682103253a9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P04AtanH3 = N3.frac (561402759235343190685176898040660614966655132575) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5267eb7fb2886bf4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-655626774586372627921 : Int) * (561402759235343190685176898040660614966655132575 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-368070680281357974146718018506105426104305462849571076925325401626575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH3) = N3.frac (-368070680281357974146718018506105426104305462849571076925325401626575) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-368070680281357974146718018506105426104305462849571076925325401626575 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297091535243959504172534273192343137778767130042882012285850203435174133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH3)) = N3.frac (297091535243959504172534273192343137778767130042882012285850203435174133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297091535243959504172534273192343137778767130042882012285850203435174133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297091535243959504172534273192343137778767130042882012285850203435174133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH3)) = q11EdgeS002G007082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P04AtanDown ^ 2) 2 3 q11EdgeS002G007082P04AtanH3 q11EdgeS002G007082P04AtanH2 q11EdgeS002G007082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fdbda8f8fb3756ef : q11EdgeS002G007082P04AtanH1 = N3.frac (37449643677652392057279513212564824716945971308184342039619535294378924892647389870335730740987) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanH1_exact : hsum (-q11EdgeS002G007082P04AtanDown ^ 2) 1 5 = q11EdgeS002G007082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge8 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (-655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P04AtanH1 = N3.frac (37449643677652392057279513212564824716945971308184342039619535294378924892647389870335730740987) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fdbda8f8fb3756ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P04AtanH2 = N3.frac (297091535243959504172534273192343137778767130042882012285850203435174133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b83c682103253a9f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-655626774586372627921 : Int) * (297091535243959504172534273192343137778767130042882012285850203435174133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-194781165008910816961363109240483699285164606762159872136340209690041526979072459933452767493 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH2) = N3.frac (-194781165008910816961363109240483699285164606762159872136340209690041526979072459933452767493) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-194781165008910816961363109240483699285164606762159872136340209690041526979072459933452767493 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37449643677652392057279513212564824716945971308184342039619535294378924892647389870335730740987 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH2)) = N3.frac (37449643677652392057279513212564824716945971308184342039619535294378924892647389870335730740987) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37449643677652392057279513212564824716945971308184342039619535294378924892647389870335730740987 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37449643677652392057279513212564824716945971308184342039619535294378924892647389870335730740987 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH2)) = q11EdgeS002G007082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P04AtanDown ^ 2) 1 4 q11EdgeS002G007082P04AtanH2 q11EdgeS002G007082P04AtanH1 q11EdgeS002G007082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_18c5e65832470aa1 : q11EdgeS002G007082P04AtanH0 = N3.frac (8508443977812891224733312135072928336647047008113249489881450035427655302269336187965333209571778409199110962375521813) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanH0_exact : hsum (-q11EdgeS002G007082P04AtanDown ^ 2) 0 6 = q11EdgeS002G007082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge8 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (-655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P04AtanH0 = N3.frac (8508443977812891224733312135072928336647047008113249489881450035427655302269336187965333209571778409199110962375521813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_18c5e65832470aa1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P04AtanH1 = N3.frac (37449643677652392057279513212564824716945971308184342039619535294378924892647389870335730740987) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fdbda8f8fb3756ef
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-655626774586372627921 : Int) * (37449643677652392057279513212564824716945971308184342039619535294378924892647389870335730740987 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-24552989093788179675867486614423028015534027646923804146102254929308818870528485069068826251736134263074411775298027 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH1) = N3.frac (-24552989093788179675867486614423028015534027646923804146102254929308818870528485069068826251736134263074411775298027) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-24552989093788179675867486614423028015534027646923804146102254929308818870528485069068826251736134263074411775298027 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8508443977812891224733312135072928336647047008113249489881450035427655302269336187965333209571778409199110962375521813 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH1)) = N3.frac (8508443977812891224733312135072928336647047008113249489881450035427655302269336187965333209571778409199110962375521813) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8508443977812891224733312135072928336647047008113249489881450035427655302269336187965333209571778409199110962375521813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8508443977812891224733312135072928336647047008113249489881450035427655302269336187965333209571778409199110962375521813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P04AtanDown ^ 2)) * q11EdgeS002G007082P04AtanH1)) = q11EdgeS002G007082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P04AtanDown ^ 2) 0 5 q11EdgeS002G007082P04AtanH1 q11EdgeS002G007082P04AtanH0 q11EdgeS002G007082P04AtanH1_exact hBridge33
theorem q11EdgeS002G007082P04AtanP0_exact : (q11EdgeS002G007082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G007082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2fd9eaf633ff39dc : q11EdgeS002G007082P04AtanP1 = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanP1_exact : (q11EdgeS002G007082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G007082P04AtanP1 = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2fd9eaf633ff39dc
  have hBridge2 : q11EdgeS002G007082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge10 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (655626774586372627921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P04AtanP0 * (q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (655626774586372627921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (655626774586372627921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P04AtanP0 * (q11EdgeS002G007082P04AtanDown ^ 2)) = q11EdgeS002G007082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P04AtanDown ^ 2) 0 q11EdgeS002G007082P04AtanP0 q11EdgeS002G007082P04AtanP1 q11EdgeS002G007082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ef9be80947b60ded : q11EdgeS002G007082P04AtanP2 = N3.frac (429846467554530265155327972482979508782241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanP2_exact : (q11EdgeS002G007082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G007082P04AtanP2 = N3.frac (429846467554530265155327972482979508782241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ef9be80947b60ded
  have hBridge2 : q11EdgeS002G007082P04AtanP1 = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2fd9eaf633ff39dc
  have hBridge3 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge10 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (655626774586372627921 : Int) * (655626774586372627921 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (429846467554530265155327972482979508782241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P04AtanP1 * (q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (429846467554530265155327972482979508782241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (429846467554530265155327972482979508782241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (429846467554530265155327972482979508782241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P04AtanP1 * (q11EdgeS002G007082P04AtanDown ^ 2)) = q11EdgeS002G007082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P04AtanDown ^ 2) 1 q11EdgeS002G007082P04AtanP1 q11EdgeS002G007082P04AtanP2 q11EdgeS002G007082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_62397322fcbb4032 : q11EdgeS002G007082P04AtanP3 = N3.frac (281818853090122549611661061458835225730490805329170353705550961) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanP3_exact : (q11EdgeS002G007082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G007082P04AtanP3 = N3.frac (281818853090122549611661061458835225730490805329170353705550961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_62397322fcbb4032
  have hBridge2 : q11EdgeS002G007082P04AtanP2 = N3.frac (429846467554530265155327972482979508782241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ef9be80947b60ded
  have hBridge3 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge10 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (429846467554530265155327972482979508782241 : Int) * (655626774586372627921 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (281818853090122549611661061458835225730490805329170353705550961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P04AtanP2 * (q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (281818853090122549611661061458835225730490805329170353705550961) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (281818853090122549611661061458835225730490805329170353705550961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (281818853090122549611661061458835225730490805329170353705550961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P04AtanP2 * (q11EdgeS002G007082P04AtanDown ^ 2)) = q11EdgeS002G007082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P04AtanDown ^ 2) 2 q11EdgeS002G007082P04AtanP2 q11EdgeS002G007082P04AtanP3 q11EdgeS002G007082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9d882481cf9ea7fd : q11EdgeS002G007082P04AtanP4 = N3.frac (184767985669107839950685685369402267476808981409939097514402574194038811246756982081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanP4_exact : (q11EdgeS002G007082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G007082P04AtanP4 = N3.frac (184767985669107839950685685369402267476808981409939097514402574194038811246756982081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d882481cf9ea7fd
  have hBridge2 : q11EdgeS002G007082P04AtanP3 = N3.frac (281818853090122549611661061458835225730490805329170353705550961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_62397322fcbb4032
  have hBridge3 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge10 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (281818853090122549611661061458835225730490805329170353705550961 : Int) * (655626774586372627921 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (184767985669107839950685685369402267476808981409939097514402574194038811246756982081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P04AtanP3 * (q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (184767985669107839950685685369402267476808981409939097514402574194038811246756982081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184767985669107839950685685369402267476808981409939097514402574194038811246756982081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (184767985669107839950685685369402267476808981409939097514402574194038811246756982081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P04AtanP3 * (q11EdgeS002G007082P04AtanDown ^ 2)) = q11EdgeS002G007082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P04AtanDown ^ 2) 3 q11EdgeS002G007082P04AtanP3 q11EdgeS002G007082P04AtanP4 q11EdgeS002G007082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_101f8e5cc1ff6975 : q11EdgeS002G007082P04AtanP5 = N3.frac (121138838491058293877440806646147643310038781521376974392520402654216632424991914447169618665691077283601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanP5_exact : (q11EdgeS002G007082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G007082P04AtanP5 = N3.frac (121138838491058293877440806646147643310038781521376974392520402654216632424991914447169618665691077283601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_101f8e5cc1ff6975
  have hBridge2 : q11EdgeS002G007082P04AtanP4 = N3.frac (184767985669107839950685685369402267476808981409939097514402574194038811246756982081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d882481cf9ea7fd
  have hBridge3 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge10 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184767985669107839950685685369402267476808981409939097514402574194038811246756982081 : Int) * (655626774586372627921 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (121138838491058293877440806646147643310038781521376974392520402654216632424991914447169618665691077283601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P04AtanP4 * (q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (121138838491058293877440806646147643310038781521376974392520402654216632424991914447169618665691077283601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121138838491058293877440806646147643310038781521376974392520402654216632424991914447169618665691077283601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (121138838491058293877440806646147643310038781521376974392520402654216632424991914447169618665691077283601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P04AtanP4 * (q11EdgeS002G007082P04AtanDown ^ 2)) = q11EdgeS002G007082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P04AtanDown ^ 2) 4 q11EdgeS002G007082P04AtanP4 q11EdgeS002G007082P04AtanP5 q11EdgeS002G007082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bea465a2c7107ac3 : q11EdgeS002G007082P04AtanP6 = N3.frac (79421865957032076130109905478689209402287044102419593039963352234407199284903316071751218308160880697464737281520624568023521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanP6_exact : (q11EdgeS002G007082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G007082P04AtanP6 = N3.frac (79421865957032076130109905478689209402287044102419593039963352234407199284903316071751218308160880697464737281520624568023521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bea465a2c7107ac3
  have hBridge2 : q11EdgeS002G007082P04AtanP5 = N3.frac (121138838491058293877440806646147643310038781521376974392520402654216632424991914447169618665691077283601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_101f8e5cc1ff6975
  have hBridge3 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25605209911 : Int) * (25605209911 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (655626774586372627921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P04AtanDown ^ 2) = (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanDown) := pow_two q11EdgeS002G007082P04AtanDown
  have hBridge10 : (q11EdgeS002G007082P04AtanDown ^ 2) = N3.frac (655626774586372627921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121138838491058293877440806646147643310038781521376974392520402654216632424991914447169618665691077283601 : Int) * (655626774586372627921 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (79421865957032076130109905478689209402287044102419593039963352234407199284903316071751218308160880697464737281520624568023521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P04AtanP5 * (q11EdgeS002G007082P04AtanDown ^ 2)) = N3.frac (79421865957032076130109905478689209402287044102419593039963352234407199284903316071751218308160880697464737281520624568023521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79421865957032076130109905478689209402287044102419593039963352234407199284903316071751218308160880697464737281520624568023521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (79421865957032076130109905478689209402287044102419593039963352234407199284903316071751218308160880697464737281520624568023521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P04AtanP5 * (q11EdgeS002G007082P04AtanDown ^ 2)) = q11EdgeS002G007082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P04AtanDown ^ 2) 5 q11EdgeS002G007082P04AtanP5 q11EdgeS002G007082P04AtanP6 q11EdgeS002G007082P04AtanP5_exact hBridge19
def q11EdgeS002G007082P04AtanSeries : QI := ⟨((213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409 : Rat) / (45045 * 2 ^ 494)), ((213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G007082P04AtanShifted : QI := ⟨((213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409 : Rat) / (45045 * 2 ^ 494)), ((213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G007082P04AtanPositive : QI := ⟨((64944659654537414503463267590423205799875293259084901884520067399129941079413784981094786865397244728037459761770658370238481985550175993990088504167577095459356664813 : Rat) / (859165191650390625 * 2 ^ 494)), ((64944659654577649675256515921933627236562469417007874095066768567590762027773739238062153257417969673288133155227752532253858760898128154203900430259797067369605635091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G007082P04AtanValue : QI := ⟨((1624982693981 : Rat) / 1099511627776), ((1624982693983 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_41d4109f30723980 : q11EdgeS002G007082P04AtanSeries.lo = N3.frac (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9fafe89c1c80a0a7 : q11EdgeS002G007082P04AtanSeries.hi = N3.frac (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanSeries_exact : atser q11EdgeS002G007082P04AtanRatio = q11EdgeS002G007082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082P04AtanRatio q11EdgeS002G007082P04AtanDown q11EdgeS002G007082P04AtanUp q11EdgeS002G007082P04AtanH0 q11EdgeS002G007082P04AtanP6 q11EdgeS002G007082P04AtanSeries
    q11EdgeS002G007082P04AtanDown_exact q11EdgeS002G007082P04AtanUp_exact q11EdgeS002G007082P04AtanH0_exact q11EdgeS002G007082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P04AtanDown = N3.frac (25605209911) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G007082P04AtanUp = N3.frac (102420839645) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082P04AtanH0 = N3.frac (8508443977812891224733312135072928336647047008113249489881450035427655302269336187965333209571778409199110962375521813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_18c5e65832470aa1
  have hBridge7 : q11EdgeS002G007082P04AtanP6 = N3.frac (79421865957032076130109905478689209402287044102419593039963352234407199284903316071751218308160880697464737281520624568023521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bea465a2c7107ac3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (25605209911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25605209911 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25605209911 : Int) * (8508443977812891224733312135072928336647047008113249489881450035427655302269336187965333209571778409199110962375521813 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (217860494067882906491106332212825915353307712561024273248728198662183500669158507751480908822144740589120889586206459230024288643 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanH0) = N3.frac (217860494067882906491106332212825915353307712561024273248728198662183500669158507751480908822144740589120889586206459230024288643) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25605209911 : Int) * (79421865957032076130109905478689209402287044102419593039963352234407199284903316071751218308160880697464737281520624568023521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2033613549353111215871596677282206143876194607718168262787456245709227214339558501357169882150445634617212683613803093340065953590316631 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanP6) = N3.frac (2033613549353111215871596677282206143876194607718168262787456245709227214339558501357169882150445634617212683613803093340065953590316631) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2033613549353111215871596677282206143876194607718168262787456245709227214339558501357169882150445634617212683613803093340065953590316631 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2033613549353111215871596677282206143876194607718168262787456245709227214339558501357169882150445634617212683613803093340065953590316631 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanP6) / (13 : Rat)) = N3.frac (2033613549353111215871596677282206143876194607718168262787456245709227214339558501357169882150445634617212683613803093340065953590316631) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((217860494067882906491106332212825915353307712561024273248728198662183500669158507751480908822144740589120889586206459230024288643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2033613549353111215871596677282206143876194607718168262787456245709227214339558501357169882150445634617212683613803093340065953590316631 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanH0) - ((q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanP6) / (13 : Rat))) = N3.frac (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((217860494067882906491106332212825915353307712561024273248728198662183500669158507751480908822144740589120889586206459230024288643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2033613549353111215871596677282206143876194607718168262787456245709227214339558501357169882150445634617212683613803093340065953590316631 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (213993955786546058967604065066561502035437931442955595140942023397468273011576301812355965114369724616181188996359241381750717952529044521309311584868239 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanH0) + ((q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanP6) / (13 : Rat))) = N3.frac (213993955786546058967604065066561502035437931442955595140942023397468273011576301812355965114369724616181188996359241381750717952529044521309311584868239) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((102420839645 : Int) * 274877906944 - (25605209911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G007082P04AtanUp - q11EdgeS002G007082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((213993955786546058967604065066561502035437931442955595140942023397468273011576301812355965114369724616181188996359241381750717952529044521309311584868239 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanH0) + ((q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P04AtanUp - q11EdgeS002G007082P04AtanDown)) = N3.frac (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082P04AtanSeries.lo = N3.frac (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_41d4109f30723980
  have hBridge52 : q11EdgeS002G007082P04AtanSeries.hi = N3.frac (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9fafe89c1c80a0a7
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanH0) - ((q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanP6) / (13 : Rat))) = q11EdgeS002G007082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanH0) + ((q11EdgeS002G007082P04AtanDown * q11EdgeS002G007082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P04AtanUp - q11EdgeS002G007082P04AtanDown)) = q11EdgeS002G007082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a576032fc1761901 : q11EdgeS002G007082P04AtanShifted.lo = N3.frac (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7fa76f920d32418f : q11EdgeS002G007082P04AtanShifted.hi = N3.frac (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanShifted_exact : atanS q11EdgeS002G007082P04AtanReduced = q11EdgeS002G007082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082P04AtanReduced q11EdgeS002G007082P04AtanRatio q11EdgeS002G007082P04AtanIndex q11EdgeS002G007082P04AtanSeries q11EdgeS002G007082P04AtanShifted
    q11EdgeS002G007082P04AtanIndex_exact q11EdgeS002G007082P04AtanRatio_exact q11EdgeS002G007082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P04AtanSeries.lo = N3.frac (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_41d4109f30723980
  have hBridge5 : q11EdgeS002G007082P04AtanSeries.hi = N3.frac (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9fafe89c1c80a0a7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082P04AtanSeries.lo) = N3.frac (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082P04AtanSeries.hi) = N3.frac (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082P04AtanShifted.lo = N3.frac (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a576032fc1761901
  have hBridge17 : q11EdgeS002G007082P04AtanShifted.hi = N3.frac (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7fa76f920d32418f
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082P04AtanSeries.lo) = q11EdgeS002G007082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082P04AtanSeries.hi) = q11EdgeS002G007082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cc9074d2f77e535b : q11EdgeS002G007082P04AtanPositive.lo = N3.frac (64944659654537414503463267590423205799875293259084901884520067399129941079413784981094786865397244728037459761770658370238481985550175993990088504167577095459356664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4809563f7c478a2c : q11EdgeS002G007082P04AtanPositive.hi = N3.frac (64944659654577649675256515921933627236562469417007874095066768567590762027773739238062153257417969673288133155227752532253858760898128154203900430259797067369605635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G007082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P04AtanPositive_exact : atanP q11EdgeS002G007082P04AtanMagnitude = q11EdgeS002G007082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082P04AtanMagnitude q11EdgeS002G007082P04AtanReduced q11EdgeS002G007082P04AtanShifted q11EdgeS002G007082P04AtanPositive
    q11EdgeS002G007082P04AtanReduced_exact q11EdgeS002G007082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P04AtanMagnitude = N3.frac (2065416645620519218099) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (1 : Int) * 192396061775000000000 < (2065416645620519218099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1873020583845519218098 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082P04AtanShifted.lo = N3.frac (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a576032fc1761901
  have hBridge24 : q11EdgeS002G007082P04AtanShifted.hi = N3.frac (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7fa76f920d32418f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (213993955788641447789101384259188336654722101954953020746840278887092575476990183203272317719568334272462883704243052440038990591570072753652412204357519 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64944659654537414503463267590423205799875293259084901884520067399129941079413784981094786865397244728037459761770658370238481985550175993990088504167577095459356664813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P04AtanShifted.hi) = N3.frac (64944659654537414503463267590423205799875293259084901884520067399129941079413784981094786865397244728037459761770658370238481985550175993990088504167577095459356664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (213993955786531966025707048005835511870464365754378533112310536491407155939793536867760591973955319428897886408111344097853274297092197864250930690615409 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64944659654577649675256515921933627236562469417007874095066768567590762027773739238062153257417969673288133155227752532253858760898128154203900430259797067369605635091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P04AtanShifted.lo) = N3.frac (64944659654577649675256515921933627236562469417007874095066768567590762027773739238062153257417969673288133155227752532253858760898128154203900430259797067369605635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082P04AtanPositive.lo = N3.frac (64944659654537414503463267590423205799875293259084901884520067399129941079413784981094786865397244728037459761770658370238481985550175993990088504167577095459356664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cc9074d2f77e535b
  have hBridge46 : q11EdgeS002G007082P04AtanPositive.hi = N3.frac (64944659654577649675256515921933627236562469417007874095066768567590762027773739238062153257417969673288133155227752532253858760898128154203900430259797067369605635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4809563f7c478a2c
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64944659654537414503463267590423205799875293259084901884520067399129941079413784981094786865397244728037459761770658370238481985550175993990088504167577095459356664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64944659654537414503463267590423205799875293259084901884520067399129941079413784981094786865397244728037459761770658370238481985550175993990088504167577095459356664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P04AtanShifted.hi) = q11EdgeS002G007082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64944659654577649675256515921933627236562469417007874095066768567590762027773739238062153257417969673288133155227752532253858760898128154203900430259797067369605635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64944659654577649675256515921933627236562469417007874095066768567590762027773739238062153257417969673288133155227752532253858760898128154203900430259797067369605635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P04AtanShifted.lo) = q11EdgeS002G007082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082P04AtanValue_exact : atanI q11EdgeS002G007082P04AtanArgument = q11EdgeS002G007082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082P04AtanArgument q11EdgeS002G007082P04AtanMagnitude q11EdgeS002G007082P04AtanPositive q11EdgeS002G007082P04AtanValue
    q11EdgeS002G007082P04AtanMagnitude_exact q11EdgeS002G007082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P04AtanArgument = N3.frac (2065416645620519218099) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (0 : Int) * 192396061775000000000 ≤ (2065416645620519218099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2065416645620519218099 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P04AtanPositive.lo = N3.frac (64944659654537414503463267590423205799875293259084901884520067399129941079413784981094786865397244728037459761770658370238481985550175993990088504167577095459356664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cc9074d2f77e535b
  have hBridge10 : q11EdgeS002G007082P04AtanPositive.hi = N3.frac (64944659654577649675256515921933627236562469417007874095066768567590762027773739238062153257417969673288133155227752532253858760898128154203900430259797067369605635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4809563f7c478a2c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1624982693981 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64944659654537414503463267590423205799875293259084901884520067399129941079413784981094786865397244728037459761770658370238481985550175993990088504167577095459356664813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29878747711990601725179956894683004932867385043546188583268129953785554291716244913947590034283295113385912799736542115251389149318383765341046516891384978296052645888 rfl
  have hInt13 : (64944659654537414503463267590423205799875293259084901884520067399129941079413784981094786865397244728037459761770658370238481985550175993990088504167577095459356664813 : Int) * 1099511627776 < ((1624982693981 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14064740865816857669377557860327362642896865999061194382497721685690967575513862073027156344621391086893588485377133299850315245829597738290778788708615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G007082P04AtanPositive.lo) = N3.frac (1624982693981) 1099511627776 := root129_rdn_cert (1624982693981 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1624982693983 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64944659654577649675256515921933627236562469417007874095066768567590762027773739238062153257417969673288133155227752532253858760898128154203900430259797067369605635091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30174298366424616236241988699354219659847948443155202218900711726842375075575748929476266135514992113249721607056453704922433219034297317287809215786226466087675887615 rfl
  have hInt17 : (64944659654577649675256515921933627236562469417007874095066768567590762027773739238062153257417969673288133155227752532253858760898128154203900430259797067369605635091 : Int) * 1099511627776 ≤ (1624982693983 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13769190211382843158315526055656147915916302599452180746865139912634146791654358057498480243389694087029779678057221710179271176113684186344016089813773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G007082P04AtanPositive.hi) = N3.frac (1624982693983) 1099511627776 := root129_rup_cert (1624982693983 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082P04AtanValue.lo = N3.frac (1624982693981) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G007082P04AtanValue.hi = N3.frac (1624982693983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1624982693981 : Int) * 1099511627776 = (1624982693981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082P04AtanPositive.lo) = q11EdgeS002G007082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1624982693983 : Int) * 1099511627776 = (1624982693983 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082P04AtanPositive.hi) = q11EdgeS002G007082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082P04 : EV := ⟨⟨((-651688417613 : Rat) / 1099511627776), ((-81461052019 : Rat) / 137438953472)⟩, ⟨((1103911695013 : Rat) / 2199023255552), ((275977924197 : Rat) / 549755813888)⟩, ⟨((1624982693981 : Rat) / 1099511627776), ((1624982693983 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G007082P04AtU_exact : edge q11EdgeS002G007082P04U q11EdgeS002G007082Y = q11EdgeS002G007082P04 := by
  refine q11Edge082_exact q11EdgeS002G007082P04U q11EdgeS002G007082Y q11EdgeS002G007082P04LogArgument q11EdgeS002G007082P04AtanArgument q11EdgeS002G007082P04LogValue q11EdgeS002G007082P04AtanValue q11EdgeS002G007082P04
    q11EdgeS002G007082P04LogArgument_exact q11EdgeS002G007082P04AtanArgument_exact q11EdgeS002G007082P04LogValue_exact q11EdgeS002G007082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P04U = N3.frac (2065416645620519218099) (1255646916662387005000) := rfl
  have hBridge5 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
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
  have hInt17 : 0 < (1255646916662387005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255646916662387004999 rfl
  have hInt18 : (0 : Int) * 1255646916662387005000 ≤ (2065416645620519218099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2065416645620519218099 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082P04LogValue.lo = N3.frac (1103911695013) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G007082P04LogValue.hi = N3.frac (275977924197) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1103911695013 : Int) * (2199023255552 : Int) = (1103911695013 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.lo) = N3.frac (1103911695013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (275977924197 : Int) * (549755813888 : Int) = (275977924197 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.hi) = N3.frac (275977924197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082P04AtanValue.lo = N3.frac (1624982693981) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G007082P04AtanValue.hi = N3.frac (1624982693983) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1103911695013 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1095111560539 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1095111560539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2065416645620519218099 : Int) * (-1095111560539 : Int) * (2761196770502753105802438901760000 : Int) = (-2261861645948713540931835982995361 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2261861645948713540931835982995361) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (1624982693981 : Int) * (4314369953910551727816310784 : Int) = (977000846170232489613359375 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082P04AtanValue.lo) = N3.frac (977000846170232489613359375) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2261861645948713540931835982995361 : Int) * 4314369953910551727816310784 + (977000846170232489613359375 : Int) * 2761196770502753105802438901760000) * (2761196770502753105802438901760000 : Int) = (-1636581104399764747579285982995361 : Int) * 2761196770502753105802438901760000 * 4314369953910551727816310784 := rfl
  have hBridge57 : ((q11EdgeS002G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P04AtanValue.lo)) = N3.frac (-1636581104399764747579285982995361) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((275977924197 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-273777889691 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.hi) - (1 : Rat)) = N3.frac (-273777889691) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2065416645620519218099 : Int) * (-273777889691 : Int) * (690299192625688276450609725440000 : Int) = (-565465410570649748738853592717409 : Int) * 1255646916662387005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.hi) - (1 : Rat))) = N3.frac (-565465410570649748738853592717409) (690299192625688276450609725440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (1624982693983 : Int) * (4314369953910551727816310784 : Int) = (977000846171434964999453125 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082P04AtanValue.hi) = N3.frac (977000846171434964999453125) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-565465410570649748738853592717409 : Int) * 4314369953910551727816310784 + (977000846171434964999453125 : Int) * 690299192625688276450609725440000) * (690299192625688276450609725440000 : Int) = (-409145275183220154338941092717409 : Int) * 690299192625688276450609725440000 * 4314369953910551727816310784 := rfl
  have hBridge77 : ((q11EdgeS002G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P04AtanValue.hi)) = N3.frac (-409145275183220154338941092717409) (690299192625688276450609725440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2761196770502753105802438901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-651688417613 : Int) * 2761196770502753105802438901760000 ≤ (-1636581104399764747579285982995361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1035952938050089701038331332132864 rfl
  have hInt80 : (-1636581104399764747579285982995361 : Int) * 1099511627776 < ((-651688417613 : Int)+1) * 2761196770502753105802438901760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1725243832452663404764107569627135 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P04AtanValue.lo))) = N3.frac (-651688417613) 1099511627776 := root129_rdn_cert (-651688417613 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690299192625688276450609725440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-651688416152 : Int)-1) * 690299192625688276450609725440000 < (-409145275183220154338941092717409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367601723019190425237282269167615 rfl
  have hInt84 : (-409145275183220154338941092717409 : Int) * 1099511627776 ≤ (-651688416152 : Int) * 690299192625688276450609725440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322697469606497851213327456272384 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P04AtanValue.hi))) = N3.frac (-651688416152) 1099511627776 := root129_rup_cert (-651688416152 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082P04.g.lo = N3.frac (-651688417613) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-651688417613 : Int) * 1099511627776 = (-651688417613 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P04AtanValue.lo))) = q11EdgeS002G007082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082P04.g.hi = N3.frac (-81461052019) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-651688416152 : Int) * 137438953472 = (-81461052019 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P04AtanValue.hi))) = q11EdgeS002G007082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082P04.l.lo = N3.frac (1103911695013) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1103911695013 : Int) * 2199023255552 = (1103911695013 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.lo) = q11EdgeS002G007082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082P04.l.hi = N3.frac (275977924197) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (275977924197 : Int) * 549755813888 = (275977924197 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P04LogValue.hi) = q11EdgeS002G007082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082P04.a.lo = N3.frac (1624982693981) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1624982693981 : Int) * 1099511627776 = (1624982693981 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G007082P04AtanValue.lo = q11EdgeS002G007082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082P04.a.hi = N3.frac (1624982693983) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1624982693983 : Int) * 1099511627776 = (1624982693983 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G007082P04AtanValue.hi = q11EdgeS002G007082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082P04_exact : edge (q11EdgeS002G007082X - pinnedEdge 4) q11EdgeS002G007082Y = q11EdgeS002G007082P04 := by
  rw [q11EdgeS002G007082P04U_exact]
  exact q11EdgeS002G007082P04AtU_exact

end Li2Lean.P0.Q11Data
end
