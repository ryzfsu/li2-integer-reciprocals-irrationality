/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G021.Coordinates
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
def q11EdgeS002G021082P01U : Rat := ((5070510237881812251023 : Rat) / 2515212799158773322500)
def q11EdgeS002G021082P01LogArgument : Rat := ((25909517672635580212931488290956250364546529 : Rat) / 6326295425052111786808718322937689006250000)
def q11EdgeS002G021082P01AtanArgument : Rat := ((5070510237881812251023 : Rat) / 446591088325000000000)
theorem q11EdgeS002G021082P01U_exact : q11EdgeS002G021082X - pinnedEdge 1 = q11EdgeS002G021082P01U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 32 - (12 : Int) * 5030425598317546645000) * (2515212799158773322500 : Int) = (5070510237881812251023 : Int) * 5030425598317546645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G021082X - pinnedEdge 1) = N3.frac (5070510237881812251023) (2515212799158773322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082P01U = N3.frac (5070510237881812251023) (2515212799158773322500) := rfl
  have hInt9 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5070510237881812251023 : Int) * 2515212799158773322500 = (5070510237881812251023 : Int) * 2515212799158773322500 := rfl
  have hBridge12 : (q11EdgeS002G021082X - pinnedEdge 1) = q11EdgeS002G021082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082P01LogArgument_exact : q11EdgeS002G021082P01U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082P01LogArgument := by
  have hBridge1 : q11EdgeS002G021082P01U = N3.frac (5070510237881812251023) (2515212799158773322500) := rfl
  have hInt2 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5070510237881812251023 : Int) * (5070510237881812251023 : Int) * (6326295425052111786808718322937689006250000 : Int) = (25710074072464272261625863290956250364546529 : Int) * 2515212799158773322500 * 2515212799158773322500 := rfl
  have hBridge6 : (q11EdgeS002G021082P01U * q11EdgeS002G021082P01U) = N3.frac (25710074072464272261625863290956250364546529) (6326295425052111786808718322937689006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01U ^ 2) = (q11EdgeS002G021082P01U * q11EdgeS002G021082P01U) := pow_two q11EdgeS002G021082P01U
  have hBridge8 : (q11EdgeS002G021082P01U ^ 2) = N3.frac (25710074072464272261625863290956250364546529) (6326295425052111786808718322937689006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt10 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178636435330000000 : Int) * (178636435330000000 : Int) * (1012207268008337885889394931670030241 : Int) = (31910976027409272208900000000000000 : Int) * 1006085119663509329 * 1006085119663509329 := rfl
  have hBridge14 : (q11EdgeS002G021082Y * q11EdgeS002G021082Y) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G021082Y ^ 2) = (q11EdgeS002G021082Y * q11EdgeS002G021082Y) := pow_two q11EdgeS002G021082Y
  have hBridge16 : (q11EdgeS002G021082Y ^ 2) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := hBridge15.trans hBridge14
  have hInt17 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25710074072464272261625863290956250364546529 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 6326295425052111786808718322937689006250000) * (6326295425052111786808718322937689006250000 : Int) = (25909517672635580212931488290956250364546529 : Int) * 6326295425052111786808718322937689006250000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082P01U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (25909517672635580212931488290956250364546529) (6326295425052111786808718322937689006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082P01LogArgument = N3.frac (25909517672635580212931488290956250364546529) (6326295425052111786808718322937689006250000) := rfl
  have hInt23 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25909517672635580212931488290956250364546529 : Int) * 6326295425052111786808718322937689006250000 = (25909517672635580212931488290956250364546529 : Int) * 6326295425052111786808718322937689006250000 := rfl
  have hBridge26 : ((q11EdgeS002G021082P01U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082P01AtanArgument_exact : q11EdgeS002G021082P01U / q11EdgeS002G021082Y = q11EdgeS002G021082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G021082P01U = N3.frac (5070510237881812251023) (2515212799158773322500) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (446591088325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5070510237881812251023 : Int) * 1006085119663509329 * (446591088325000000000 : Int) = (5070510237881812251023 : Int) * 2515212799158773322500 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082P01U / q11EdgeS002G021082Y) = N3.frac (5070510237881812251023) (446591088325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082P01AtanArgument = N3.frac (5070510237881812251023) (446591088325000000000) := rfl
  have hInt10 : (446591088325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (446591088325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5070510237881812251023 : Int) * 446591088325000000000 = (5070510237881812251023 : Int) * 446591088325000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082P01U / q11EdgeS002G021082Y) = q11EdgeS002G021082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082P01LogK : Int := 2
def q11EdgeS002G021082P01LogDown : Rat := ((140721257649 : Rat) / 137438953472)
def q11EdgeS002G021082P01LogUp : Rat := ((1125770061193 : Rat) / 1099511627776)
def q11EdgeS002G021082P01LogY : Rat := ((3282304177 : Rat) / 278160211121)
theorem q11EdgeS002G021082P01LogK_exact : logRed q11EdgeS002G021082P01LogArgument = q11EdgeS002G021082P01LogK := by
  have hBridge1 : q11EdgeS002G021082P01LogArgument = N3.frac (25909517672635580212931488290956250364546529) (6326295425052111786808718322937689006250000) := rfl
  have hInt2 : (6326295425052111786808718322937689006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2669994905692796091954788310152220973774431 : Int) * 25909517672635580212931488290956250364546529 + (10935037892942634008410863633626117471288776 : Int) * 6326295425052111786808718322937689006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082P01LogArgument.num = (25909517672635580212931488290956250364546529 : Int) ∧ q11EdgeS002G021082P01LogArgument.den = (6326295425052111786808718322937689006250000 : Nat) := N3.canonical hInt2 (-2669994905692796091954788310152220973774431) (10935037892942634008410863633626117471288776) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25909517672635580212931488290956250364546529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25909517672635580212931488290956250364546529 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25909517672635580212931488290956250364546529 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6326295425052111786808718322937689006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6326295425052111786808718322937689006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6326295425052111786808718322937689006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25909517672635580212931488290956250364546529 : Int) * 1 * (25305181700208447147234873291750756025000000 : Int) = (25909517672635580212931488290956250364546529 : Int) * 6326295425052111786808718322937689006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082P01LogArgument / pow2z (2 : Int)) = N3.frac (25909517672635580212931488290956250364546529) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25909517672635580212931488290956250364546529 : Int) * 3 ≤ (4 : Int) * 25305181700208447147234873291750756025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23492173782927047950145028294134273006360413 rfl
  have hBridge42 : (q11EdgeS002G021082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt45 : (2 : Int) * 25305181700208447147234873291750756025000000 ≤ (25909517672635580212931488290956250364546529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27118189617489846344324718289367239043639587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G021082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G021082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25909517672635580212931488290956250364546529 : Int) - (Nat.log2 6326295425052111786808718322937689006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G021082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G021082P01LogDown_exact : rdn (q11EdgeS002G021082P01LogArgument / pow2z q11EdgeS002G021082P01LogK) = q11EdgeS002G021082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G021082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P01LogArgument = N3.frac (25909517672635580212931488290956250364546529) (6326295425052111786808718322937689006250000) := rfl
  have hInt10 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25909517672635580212931488290956250364546529 : Int) * 1 * (25305181700208447147234873291750756025000000 : Int) = (25909517672635580212931488290956250364546529 : Int) * 6326295425052111786808718322937689006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P01LogArgument / pow2z q11EdgeS002G021082P01LogK) = N3.frac (25909517672635580212931488290956250364546529) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25305181700208447147234873291750756025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1125770061192 : Int) * 25305181700208447147234873291750756025000000 ≤ (25909517672635580212931488290956250364546529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12243747876616236304976058847434819080789504 rfl
  have hInt18 : (25909517672635580212931488290956250364546529 : Int) * 1099511627776 < ((1125770061192 : Int)+1) * 25305181700208447147234873291750756025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13061433823592210842258814444315936944210495 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082P01LogArgument / pow2z q11EdgeS002G021082P01LogK)) = N3.frac (1125770061192) 1099511627776 := root129_rdn_cert (1125770061192 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P01LogDown = N3.frac (140721257649) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125770061192 : Int) * 137438953472 = (140721257649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082P01LogArgument / pow2z q11EdgeS002G021082P01LogK)) = q11EdgeS002G021082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P01LogUp_exact : rup (q11EdgeS002G021082P01LogArgument / pow2z q11EdgeS002G021082P01LogK) = q11EdgeS002G021082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G021082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P01LogArgument = N3.frac (25909517672635580212931488290956250364546529) (6326295425052111786808718322937689006250000) := rfl
  have hInt10 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25909517672635580212931488290956250364546529 : Int) * 1 * (25305181700208447147234873291750756025000000 : Int) = (25909517672635580212931488290956250364546529 : Int) * 6326295425052111786808718322937689006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P01LogArgument / pow2z q11EdgeS002G021082P01LogK) = N3.frac (25909517672635580212931488290956250364546529) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25305181700208447147234873291750756025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1125770061193 : Int)-1) * 25305181700208447147234873291750756025000000 < (25909517672635580212931488290956250364546529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12243747876616236304976058847434819080789503 rfl
  have hInt18 : (25909517672635580212931488290956250364546529 : Int) * 1099511627776 ≤ (1125770061193 : Int) * 25305181700208447147234873291750756025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13061433823592210842258814444315936944210496 rfl
  have hBridge19 : (rup (q11EdgeS002G021082P01LogArgument / pow2z q11EdgeS002G021082P01LogK)) = N3.frac (1125770061193) 1099511627776 := root129_rup_cert (1125770061193 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P01LogUp = N3.frac (1125770061193) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125770061193 : Int) * 1099511627776 = (1125770061193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082P01LogArgument / pow2z q11EdgeS002G021082P01LogK)) = q11EdgeS002G021082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P01LogY_exact : logCoordinate q11EdgeS002G021082P01LogDown = q11EdgeS002G021082P01LogY := by
  have hBridge1 : q11EdgeS002G021082P01LogDown = N3.frac (140721257649) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((140721257649 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (3282304177 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082P01LogDown - (1 : Rat)) = N3.frac (3282304177) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((140721257649 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (278160211121 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082P01LogDown + (1 : Rat)) = N3.frac (278160211121) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3282304177 : Int) * 137438953472 * (278160211121 : Int) = (3282304177 : Int) * 137438953472 * (278160211121 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082P01LogDown - (1 : Rat)) / (q11EdgeS002G021082P01LogDown + (1 : Rat))) = N3.frac (3282304177) (278160211121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082P01LogDown = ((q11EdgeS002G021082P01LogDown - (1 : Rat)) / (q11EdgeS002G021082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082P01LogDown = N3.frac (3282304177) (278160211121) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt23 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3282304177 : Int) * 278160211121 = (3282304177 : Int) * 278160211121 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082P01LogDown = q11EdgeS002G021082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082P01LogH0 : Rat := ((9608895501888211930756625826506023033494615372479168468882139958183745352451647586157001176419803021281479939637910508 : Rat) / 9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465)
def q11EdgeS002G021082P01LogH1 : Rat := ((41397901582007083517931040035285426549562054137470814353297057397218576642292455537042381652067 : Rat) / 124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865)
def q11EdgeS002G021082P01LogH2 : Rat := ((321030632915580019829745245758245286839380837115867716452574420301452128 : Rat) / 1604993517887517018418001674607172267663615056020225252554831990661028265)
def q11EdgeS002G021082P01LogH3 : Rat := ((592737303524874807559448488870913607009777527855 : Rat) / 4148711773475336585882427527032437544056965116533)
def q11EdgeS002G021082P01LogH4 : Rat := ((851201095246065377669012 : Rat) / 7659937202037049915587459)
def q11EdgeS002G021082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P01LogP1 : Rat := ((10773520710351647329 : Rat) / 77373103050879292076641)
def q11EdgeS002G021082P01LogP2 : Rat := ((116068748496375863663319023023992834241 : Rat) / 5986597075721986415414758336266143642217842881)
def q11EdgeS002G021082P01LogP3 : Rat := ((1250469065750301992510027300523227916308287214185987392289 : Rat) / 463201592463929875445310728602358518806238111405548413435737948242721)
def q11EdgeS002G021082P01LogP4 : Rat := ((13471954377514954312029263081461918898343552445888985702057789180916102046081 : Rat) / 35839344547043039150944718719488975893818708954150411695810259393958991191513680724802380161)
def q11EdgeS002G021082P01LogP5 : Rat := ((145140379495069895388614059275550523260079040166573274563981760210061373535041272895105818567649 : Rat) / 2773001298914329892703451999747322622351251913899419771051724950091893670316657383700112742343001529936105229919201)
def q11EdgeS002G021082P01LogP6 : Rat := ((1563672884398433087646254763184026709949893271980458190051032920768557983733399625169852745498393095782462376659521 : Rat) / 214555715261120577980490206177286328243226735146536563378291267986209239931044911149725110600890533899654533057352840242322205011929483841)
theorem q11EdgeS002G021082P01LogH6_exact : hsum (q11EdgeS002G021082P01LogY ^ 2) 6 0 = q11EdgeS002G021082P01LogH6 := by
  have hBridge1 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt2 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge6 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge8 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082P01LogH5_exact : hsum (q11EdgeS002G021082P01LogY ^ 2) 5 1 = q11EdgeS002G021082P01LogH5 := by
  have hBridge1 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt2 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge6 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge8 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10773520710351647329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77373103050879292076641 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH6)) = q11EdgeS002G021082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P01LogY ^ 2) 5 0 q11EdgeS002G021082P01LogH6 q11EdgeS002G021082P01LogH5 q11EdgeS002G021082P01LogH6_exact hBridge32
theorem q11EdgeS002G021082P01LogH4_exact : hsum (q11EdgeS002G021082P01LogY ^ 2) 4 2 = q11EdgeS002G021082P01LogH4 := by
  have hBridge1 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt2 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge6 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge8 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P01LogH4 = N3.frac (851201095246065377669012) (7659937202037049915587459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (851104133559672212843051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10773520710351647329 : Int) * (1 : Int) * (851104133559672212843051 : Int) = (10773520710351647329 : Int) * 77373103050879292076641 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH5) = N3.frac (10773520710351647329) (851104133559672212843051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (851104133559672212843051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7659937202037049915587459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 851104133559672212843051 + (10773520710351647329 : Int) * 9) * (7659937202037049915587459 : Int) = (851201095246065377669012 : Int) * 9 * 851104133559672212843051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH5)) = N3.frac (851201095246065377669012) (7659937202037049915587459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7659937202037049915587459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7659937202037049915587459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (851201095246065377669012 : Int) * 7659937202037049915587459 = (851201095246065377669012 : Int) * 7659937202037049915587459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH5)) = q11EdgeS002G021082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P01LogY ^ 2) 4 1 q11EdgeS002G021082P01LogH5 q11EdgeS002G021082P01LogH4 q11EdgeS002G021082P01LogH5_exact hBridge32
theorem q11EdgeS002G021082P01LogH3_exact : hsum (q11EdgeS002G021082P01LogY ^ 2) 3 3 = q11EdgeS002G021082P01LogH3 := by
  have hBridge1 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt2 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge6 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge8 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P01LogH3 = N3.frac (592737303524874807559448488870913607009777527855) (4148711773475336585882427527032437544056965116533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P01LogH4 = N3.frac (851201095246065377669012) (7659937202037049915587459) := rfl
  have hInt19 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7659937202037049915587459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (592673110496476655126061075290348220579566445219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10773520710351647329 : Int) * (851201095246065377669012 : Int) * (592673110496476655126061075290348220579566445219 : Int) = (9170432628307490483916225795055204315868948 : Int) * 77373103050879292076641 * 7659937202037049915587459 := rfl
  have hBridge23 : ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH4) = N3.frac (9170432628307490483916225795055204315868948) (592673110496476655126061075290348220579566445219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (592673110496476655126061075290348220579566445219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4148711773475336585882427527032437544056965116533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 592673110496476655126061075290348220579566445219 + (9170432628307490483916225795055204315868948 : Int) * 7) * (4148711773475336585882427527032437544056965116533 : Int) = (592737303524874807559448488870913607009777527855 : Int) * 7 * 592673110496476655126061075290348220579566445219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH4)) = N3.frac (592737303524874807559448488870913607009777527855) (4148711773475336585882427527032437544056965116533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4148711773475336585882427527032437544056965116533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4148711773475336585882427527032437544056965116533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (592737303524874807559448488870913607009777527855 : Int) * 4148711773475336585882427527032437544056965116533 = (592737303524874807559448488870913607009777527855 : Int) * 4148711773475336585882427527032437544056965116533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH4)) = q11EdgeS002G021082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P01LogY ^ 2) 3 2 q11EdgeS002G021082P01LogH4 q11EdgeS002G021082P01LogH3 q11EdgeS002G021082P01LogH4_exact hBridge32
theorem q11EdgeS002G021082P01LogH2_exact : hsum (q11EdgeS002G021082P01LogY ^ 2) 2 4 = q11EdgeS002G021082P01LogH2 := by
  have hBridge1 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt2 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge6 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge8 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P01LogH2 = N3.frac (321030632915580019829745245758245286839380837115867716452574420301452128) (1604993517887517018418001674607172267663615056020225252554831990661028265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P01LogH3 = N3.frac (592737303524874807559448488870913607009777527855) (4148711773475336585882427527032437544056965116533) := rfl
  have hInt19 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4148711773475336585882427527032437544056965116533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (320998703577503403683600334921434453532723011204045050510966398132205653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10773520710351647329 : Int) * (592737303524874807559448488870913607009777527855 : Int) * (320998703577503403683600334921434453532723011204045050510966398132205653 : Int) = (6385867615323229228982167362166661331565182364533188321604433849295 : Int) * 77373103050879292076641 * 4148711773475336585882427527032437544056965116533 := rfl
  have hBridge23 : ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH3) = N3.frac (6385867615323229228982167362166661331565182364533188321604433849295) (320998703577503403683600334921434453532723011204045050510966398132205653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (320998703577503403683600334921434453532723011204045050510966398132205653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1604993517887517018418001674607172267663615056020225252554831990661028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 320998703577503403683600334921434453532723011204045050510966398132205653 + (6385867615323229228982167362166661331565182364533188321604433849295 : Int) * 5) * (1604993517887517018418001674607172267663615056020225252554831990661028265 : Int) = (321030632915580019829745245758245286839380837115867716452574420301452128 : Int) * 5 * 320998703577503403683600334921434453532723011204045050510966398132205653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH3)) = N3.frac (321030632915580019829745245758245286839380837115867716452574420301452128) (1604993517887517018418001674607172267663615056020225252554831990661028265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1604993517887517018418001674607172267663615056020225252554831990661028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1604993517887517018418001674607172267663615056020225252554831990661028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (321030632915580019829745245758245286839380837115867716452574420301452128 : Int) * 1604993517887517018418001674607172267663615056020225252554831990661028265 = (321030632915580019829745245758245286839380837115867716452574420301452128 : Int) * 1604993517887517018418001674607172267663615056020225252554831990661028265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH3)) = q11EdgeS002G021082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P01LogY ^ 2) 2 3 q11EdgeS002G021082P01LogH3 q11EdgeS002G021082P01LogH2 q11EdgeS002G021082P01LogH3_exact hBridge32
theorem q11EdgeS002G021082P01LogH1_exact : hsum (q11EdgeS002G021082P01LogY ^ 2) 1 5 = q11EdgeS002G021082P01LogH1 := by
  have hBridge1 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt2 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge6 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge8 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P01LogH1 = N3.frac (41397901582007083517931040035285426549562054137470814353297057397218576642292455537042381652067) (124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P01LogH2 = N3.frac (321030632915580019829745245758245286839380837115867716452574420301452128) (1604993517887517018418001674607172267663615056020225252554831990661028265) := rfl
  have hInt19 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1604993517887517018418001674607172267663615056020225252554831990661028265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10773520710351647329 : Int) * (321030632915580019829745245758245286839380837115867716452574420301452128 : Int) * (124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 : Int) = (3458630172373298589889914275659392201445295427088844636207797195941816094154299895632566112 : Int) * 77373103050879292076641 * 1604993517887517018418001674607172267663615056020225252554831990661028265 := rfl
  have hBridge23 : ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH2) = N3.frac (3458630172373298589889914275659392201445295427088844636207797195941816094154299895632566112) (124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 + (3458630172373298589889914275659392201445295427088844636207797195941816094154299895632566112 : Int) * 3) * (124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 : Int) = (41397901582007083517931040035285426549562054137470814353297057397218576642292455537042381652067 : Int) * 3 * 124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH2)) = N3.frac (41397901582007083517931040035285426549562054137470814353297057397218576642292455537042381652067) (124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41397901582007083517931040035285426549562054137470814353297057397218576642292455537042381652067 : Int) * 124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 = (41397901582007083517931040035285426549562054137470814353297057397218576642292455537042381652067 : Int) * 124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH2)) = q11EdgeS002G021082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P01LogY ^ 2) 1 4 q11EdgeS002G021082P01LogH2 q11EdgeS002G021082P01LogH1 q11EdgeS002G021082P01LogH2_exact hBridge32
theorem q11EdgeS002G021082P01LogH0_exact : hsum (q11EdgeS002G021082P01LogY ^ 2) 0 6 = q11EdgeS002G021082P01LogH0 := by
  have hBridge1 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt2 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge6 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge8 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P01LogH0 = N3.frac (9608895501888211930756625826506023033494615372479168468882139958183745352451647586157001176419803021281479939637910508) (9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P01LogH1 = N3.frac (41397901582007083517931040035285426549562054137470814353297057397218576642292455537042381652067) (124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865) := rfl
  have hInt19 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10773520710351647329 : Int) * (41397901582007083517931040035285426549562054137470814353297057397218576642292455537042381652067 : Int) * (9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 : Int) = (446001150058852539164647381550147047527490817678962187913006115333784804429751636110524201302720052875317967879043 : Int) * 77373103050879292076641 * 124183328855504130658023450363029301472081826526131176525982548800067904478594903711440247257865 := rfl
  have hBridge23 : ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH1) = N3.frac (446001150058852539164647381550147047527490817678962187913006115333784804429751636110524201302720052875317967879043) (9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 + (446001150058852539164647381550147047527490817678962187913006115333784804429751636110524201302720052875317967879043 : Int) * 1) * (9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 : Int) = (9608895501888211930756625826506023033494615372479168468882139958183745352451647586157001176419803021281479939637910508 : Int) * 1 * 9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH1)) = N3.frac (9608895501888211930756625826506023033494615372479168468882139958183745352451647586157001176419803021281479939637910508) (9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9608895501888211930756625826506023033494615372479168468882139958183745352451647586157001176419803021281479939637910508 : Int) * 9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 = (9608895501888211930756625826506023033494615372479168468882139958183745352451647586157001176419803021281479939637910508 : Int) * 9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P01LogY ^ 2) * q11EdgeS002G021082P01LogH1)) = q11EdgeS002G021082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P01LogY ^ 2) 0 5 q11EdgeS002G021082P01LogH1 q11EdgeS002G021082P01LogH0 q11EdgeS002G021082P01LogH1_exact hBridge32
theorem q11EdgeS002G021082P01LogP0_exact : (q11EdgeS002G021082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P01LogP0 := by
  have hBridge1 : q11EdgeS002G021082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082P01LogP1_exact : (q11EdgeS002G021082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P01LogP1 := by
  have hBridge1 : q11EdgeS002G021082P01LogP1 = N3.frac (10773520710351647329) (77373103050879292076641) := rfl
  have hBridge2 : q11EdgeS002G021082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt4 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge8 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge10 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10773520710351647329 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 1 * 77373103050879292076641 := rfl
  have hBridge15 : (q11EdgeS002G021082P01LogP0 * (q11EdgeS002G021082P01LogY ^ 2)) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10773520710351647329 : Int) * 77373103050879292076641 = (10773520710351647329 : Int) * 77373103050879292076641 := rfl
  have hBridge19 : (q11EdgeS002G021082P01LogP0 * (q11EdgeS002G021082P01LogY ^ 2)) = q11EdgeS002G021082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P01LogY ^ 2) 0 q11EdgeS002G021082P01LogP0 q11EdgeS002G021082P01LogP1 q11EdgeS002G021082P01LogP0_exact hBridge19
theorem q11EdgeS002G021082P01LogP2_exact : (q11EdgeS002G021082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P01LogP2 := by
  have hBridge1 : q11EdgeS002G021082P01LogP2 = N3.frac (116068748496375863663319023023992834241) (5986597075721986415414758336266143642217842881) := rfl
  have hBridge2 : q11EdgeS002G021082P01LogP1 = N3.frac (10773520710351647329) (77373103050879292076641) := rfl
  have hBridge3 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt4 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge8 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge10 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge9.trans hBridge8
  have hInt11 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5986597075721986415414758336266143642217842881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10773520710351647329 : Int) * (10773520710351647329 : Int) * (5986597075721986415414758336266143642217842881 : Int) = (116068748496375863663319023023992834241 : Int) * 77373103050879292076641 * 77373103050879292076641 := rfl
  have hBridge15 : (q11EdgeS002G021082P01LogP1 * (q11EdgeS002G021082P01LogY ^ 2)) = N3.frac (116068748496375863663319023023992834241) (5986597075721986415414758336266143642217842881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5986597075721986415414758336266143642217842881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5986597075721986415414758336266143642217842881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116068748496375863663319023023992834241 : Int) * 5986597075721986415414758336266143642217842881 = (116068748496375863663319023023992834241 : Int) * 5986597075721986415414758336266143642217842881 := rfl
  have hBridge19 : (q11EdgeS002G021082P01LogP1 * (q11EdgeS002G021082P01LogY ^ 2)) = q11EdgeS002G021082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P01LogY ^ 2) 1 q11EdgeS002G021082P01LogP1 q11EdgeS002G021082P01LogP2 q11EdgeS002G021082P01LogP1_exact hBridge19
theorem q11EdgeS002G021082P01LogP3_exact : (q11EdgeS002G021082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P01LogP3 := by
  have hBridge1 : q11EdgeS002G021082P01LogP3 = N3.frac (1250469065750301992510027300523227916308287214185987392289) (463201592463929875445310728602358518806238111405548413435737948242721) := rfl
  have hBridge2 : q11EdgeS002G021082P01LogP2 = N3.frac (116068748496375863663319023023992834241) (5986597075721986415414758336266143642217842881) := rfl
  have hBridge3 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt4 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge8 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge10 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge9.trans hBridge8
  have hInt11 : (5986597075721986415414758336266143642217842881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (463201592463929875445310728602358518806238111405548413435737948242721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116068748496375863663319023023992834241 : Int) * (10773520710351647329 : Int) * (463201592463929875445310728602358518806238111405548413435737948242721 : Int) = (1250469065750301992510027300523227916308287214185987392289 : Int) * 5986597075721986415414758336266143642217842881 * 77373103050879292076641 := rfl
  have hBridge15 : (q11EdgeS002G021082P01LogP2 * (q11EdgeS002G021082P01LogY ^ 2)) = N3.frac (1250469065750301992510027300523227916308287214185987392289) (463201592463929875445310728602358518806238111405548413435737948242721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (463201592463929875445310728602358518806238111405548413435737948242721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463201592463929875445310728602358518806238111405548413435737948242721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1250469065750301992510027300523227916308287214185987392289 : Int) * 463201592463929875445310728602358518806238111405548413435737948242721 = (1250469065750301992510027300523227916308287214185987392289 : Int) * 463201592463929875445310728602358518806238111405548413435737948242721 := rfl
  have hBridge19 : (q11EdgeS002G021082P01LogP2 * (q11EdgeS002G021082P01LogY ^ 2)) = q11EdgeS002G021082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P01LogY ^ 2) 2 q11EdgeS002G021082P01LogP2 q11EdgeS002G021082P01LogP3 q11EdgeS002G021082P01LogP2_exact hBridge19
theorem q11EdgeS002G021082P01LogP4_exact : (q11EdgeS002G021082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P01LogP4 := by
  have hBridge1 : q11EdgeS002G021082P01LogP4 = N3.frac (13471954377514954312029263081461918898343552445888985702057789180916102046081) (35839344547043039150944718719488975893818708954150411695810259393958991191513680724802380161) := rfl
  have hBridge2 : q11EdgeS002G021082P01LogP3 = N3.frac (1250469065750301992510027300523227916308287214185987392289) (463201592463929875445310728602358518806238111405548413435737948242721) := rfl
  have hBridge3 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt4 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge8 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge10 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge9.trans hBridge8
  have hInt11 : (463201592463929875445310728602358518806238111405548413435737948242721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35839344547043039150944718719488975893818708954150411695810259393958991191513680724802380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1250469065750301992510027300523227916308287214185987392289 : Int) * (10773520710351647329 : Int) * (35839344547043039150944718719488975893818708954150411695810259393958991191513680724802380161 : Int) = (13471954377514954312029263081461918898343552445888985702057789180916102046081 : Int) * 463201592463929875445310728602358518806238111405548413435737948242721 * 77373103050879292076641 := rfl
  have hBridge15 : (q11EdgeS002G021082P01LogP3 * (q11EdgeS002G021082P01LogY ^ 2)) = N3.frac (13471954377514954312029263081461918898343552445888985702057789180916102046081) (35839344547043039150944718719488975893818708954150411695810259393958991191513680724802380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35839344547043039150944718719488975893818708954150411695810259393958991191513680724802380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35839344547043039150944718719488975893818708954150411695810259393958991191513680724802380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13471954377514954312029263081461918898343552445888985702057789180916102046081 : Int) * 35839344547043039150944718719488975893818708954150411695810259393958991191513680724802380161 = (13471954377514954312029263081461918898343552445888985702057789180916102046081 : Int) * 35839344547043039150944718719488975893818708954150411695810259393958991191513680724802380161 := rfl
  have hBridge19 : (q11EdgeS002G021082P01LogP3 * (q11EdgeS002G021082P01LogY ^ 2)) = q11EdgeS002G021082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P01LogY ^ 2) 3 q11EdgeS002G021082P01LogP3 q11EdgeS002G021082P01LogP4 q11EdgeS002G021082P01LogP3_exact hBridge19
theorem q11EdgeS002G021082P01LogP5_exact : (q11EdgeS002G021082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P01LogP5 := by
  have hBridge1 : q11EdgeS002G021082P01LogP5 = N3.frac (145140379495069895388614059275550523260079040166573274563981760210061373535041272895105818567649) (2773001298914329892703451999747322622351251913899419771051724950091893670316657383700112742343001529936105229919201) := rfl
  have hBridge2 : q11EdgeS002G021082P01LogP4 = N3.frac (13471954377514954312029263081461918898343552445888985702057789180916102046081) (35839344547043039150944718719488975893818708954150411695810259393958991191513680724802380161) := rfl
  have hBridge3 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt4 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge8 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge10 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge9.trans hBridge8
  have hInt11 : (35839344547043039150944718719488975893818708954150411695810259393958991191513680724802380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2773001298914329892703451999747322622351251913899419771051724950091893670316657383700112742343001529936105229919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13471954377514954312029263081461918898343552445888985702057789180916102046081 : Int) * (10773520710351647329 : Int) * (2773001298914329892703451999747322622351251913899419771051724950091893670316657383700112742343001529936105229919201 : Int) = (145140379495069895388614059275550523260079040166573274563981760210061373535041272895105818567649 : Int) * 35839344547043039150944718719488975893818708954150411695810259393958991191513680724802380161 * 77373103050879292076641 := rfl
  have hBridge15 : (q11EdgeS002G021082P01LogP4 * (q11EdgeS002G021082P01LogY ^ 2)) = N3.frac (145140379495069895388614059275550523260079040166573274563981760210061373535041272895105818567649) (2773001298914329892703451999747322622351251913899419771051724950091893670316657383700112742343001529936105229919201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2773001298914329892703451999747322622351251913899419771051724950091893670316657383700112742343001529936105229919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2773001298914329892703451999747322622351251913899419771051724950091893670316657383700112742343001529936105229919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145140379495069895388614059275550523260079040166573274563981760210061373535041272895105818567649 : Int) * 2773001298914329892703451999747322622351251913899419771051724950091893670316657383700112742343001529936105229919201 = (145140379495069895388614059275550523260079040166573274563981760210061373535041272895105818567649 : Int) * 2773001298914329892703451999747322622351251913899419771051724950091893670316657383700112742343001529936105229919201 := rfl
  have hBridge19 : (q11EdgeS002G021082P01LogP4 * (q11EdgeS002G021082P01LogY ^ 2)) = q11EdgeS002G021082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P01LogY ^ 2) 4 q11EdgeS002G021082P01LogP4 q11EdgeS002G021082P01LogP5 q11EdgeS002G021082P01LogP4_exact hBridge19
theorem q11EdgeS002G021082P01LogP6_exact : (q11EdgeS002G021082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P01LogP6 := by
  have hBridge1 : q11EdgeS002G021082P01LogP6 = N3.frac (1563672884398433087646254763184026709949893271980458190051032920768557983733399625169852745498393095782462376659521) (214555715261120577980490206177286328243226735146536563378291267986209239931044911149725110600890533899654533057352840242322205011929483841) := rfl
  have hBridge2 : q11EdgeS002G021082P01LogP5 = N3.frac (145140379495069895388614059275550523260079040166573274563981760210061373535041272895105818567649) (2773001298914329892703451999747322622351251913899419771051724950091893670316657383700112742343001529936105229919201) := rfl
  have hBridge3 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hInt4 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge8 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge10 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge9.trans hBridge8
  have hInt11 : (2773001298914329892703451999747322622351251913899419771051724950091893670316657383700112742343001529936105229919201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214555715261120577980490206177286328243226735146536563378291267986209239931044911149725110600890533899654533057352840242322205011929483841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145140379495069895388614059275550523260079040166573274563981760210061373535041272895105818567649 : Int) * (10773520710351647329 : Int) * (214555715261120577980490206177286328243226735146536563378291267986209239931044911149725110600890533899654533057352840242322205011929483841 : Int) = (1563672884398433087646254763184026709949893271980458190051032920768557983733399625169852745498393095782462376659521 : Int) * 2773001298914329892703451999747322622351251913899419771051724950091893670316657383700112742343001529936105229919201 * 77373103050879292076641 := rfl
  have hBridge15 : (q11EdgeS002G021082P01LogP5 * (q11EdgeS002G021082P01LogY ^ 2)) = N3.frac (1563672884398433087646254763184026709949893271980458190051032920768557983733399625169852745498393095782462376659521) (214555715261120577980490206177286328243226735146536563378291267986209239931044911149725110600890533899654533057352840242322205011929483841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214555715261120577980490206177286328243226735146536563378291267986209239931044911149725110600890533899654533057352840242322205011929483841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214555715261120577980490206177286328243226735146536563378291267986209239931044911149725110600890533899654533057352840242322205011929483841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1563672884398433087646254763184026709949893271980458190051032920768557983733399625169852745498393095782462376659521 : Int) * 214555715261120577980490206177286328243226735146536563378291267986209239931044911149725110600890533899654533057352840242322205011929483841 = (1563672884398433087646254763184026709949893271980458190051032920768557983733399625169852745498393095782462376659521 : Int) * 214555715261120577980490206177286328243226735146536563378291267986209239931044911149725110600890533899654533057352840242322205011929483841 := rfl
  have hBridge19 : (q11EdgeS002G021082P01LogP5 * (q11EdgeS002G021082P01LogY ^ 2)) = q11EdgeS002G021082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P01LogY ^ 2) 5 q11EdgeS002G021082P01LogP5 q11EdgeS002G021082P01LogP6 q11EdgeS002G021082P01LogP5_exact hBridge19
def q11EdgeS002G021082P01LogPositive : QI := ⟨((387549139163 : Rat) / 274877906944), ((775098278327 : Rat) / 549755813888)⟩
theorem q11EdgeS002G021082P01LogPositive_exact : logPos q11EdgeS002G021082P01LogArgument q11EdgeS002G021082P01LogK = q11EdgeS002G021082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082P01LogArgument q11EdgeS002G021082P01LogK q11EdgeS002G021082P01LogDown q11EdgeS002G021082P01LogUp q11EdgeS002G021082P01LogY q11EdgeS002G021082P01LogH0 q11EdgeS002G021082P01LogP6 q11EdgeS002G021082P01LogPositive
    q11EdgeS002G021082P01LogDown_exact q11EdgeS002G021082P01LogUp_exact q11EdgeS002G021082P01LogY_exact q11EdgeS002G021082P01LogH0_exact q11EdgeS002G021082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P01LogDown = N3.frac (140721257649) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G021082P01LogUp = N3.frac (1125770061193) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P01LogY = N3.frac (3282304177) (278160211121) := rfl
  have hBridge7 : q11EdgeS002G021082P01LogH0 = N3.frac (9608895501888211930756625826506023033494615372479168468882139958183745352451647586157001176419803021281479939637910508) (9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465) := rfl
  have hBridge8 : q11EdgeS002G021082P01LogP6 = N3.frac (1563672884398433087646254763184026709949893271980458190051032920768557983733399625169852745498393095782462376659521) (214555715261120577980490206177286328243226735146536563378291267986209239931044911149725110600890533899654533057352840242322205011929483841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (140721257649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140721257648 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (278160211121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278160211120 rfl
  have hInt15 : (0 : Int) * 278160211121 ≤ (3282304177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3282304177 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G021082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3282304177 : Int) * (9608895501888211930756625826506023033494615372479168468882139958183745352451647586157001176419803021281479939637910508 : Int) * (2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265 : Int) = (31539317842204189407383707720766796718497586944096785510898542505445112703856380062575092339156633362269421498615221527960591916 : Int) * 278160211121 * 9608449500738153078217461179124472886447087881661489506694226952068411567647217834520890652218500301228604621670031465 := rfl
  have hBridge21 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogH0) = N3.frac (31539317842204189407383707720766796718497586944096785510898542505445112703856380062575092339156633362269421498615221527960591916) (2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (31539317842204189407383707720766796718497586944096785510898542505445112703856380062575092339156633362269421498615221527960591916 : Int) * (2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265 : Int) = (63078635684408378814767415441533593436995173888193571021797085010890225407712760125150184678313266724538842997230443055921183832 : Int) * 1 * 2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogH0)) = N3.frac (63078635684408378814767415441533593436995173888193571021797085010890225407712760125150184678313266724538842997230443055921183832) (2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (214555715261120577980490206177286328243226735146536563378291267986209239931044911149725110600890533899654533057352840242322205011929483841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (59680863054250461614090699569346783419002853686632161341251296091274750695700395967540223605858786080138312344197939643193329345424549548777117995761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3282304177 : Int) * (1563672884398433087646254763184026709949893271980458190051032920768557983733399625169852745498393095782462376659521 : Int) * (59680863054250461614090699569346783419002853686632161341251296091274750695700395967540223605858786080138312344197939643193329345424549548777117995761 : Int) = (5132450039922615055836309107605076689748102147325654979578365199003147920274835644105242001024293605074737342254893085119217 : Int) * 278160211121 * 214555715261120577980490206177286328243226735146536563378291267986209239931044911149725110600890533899654533057352840242322205011929483841 := rfl
  have hBridge31 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogP6) = N3.frac (5132450039922615055836309107605076689748102147325654979578365199003147920274835644105242001024293605074737342254893085119217) (59680863054250461614090699569346783419002853686632161341251296091274750695700395967540223605858786080138312344197939643193329345424549548777117995761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (278160211121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3282304177 : Int) * (3282304177 : Int) * (77373103050879292076641 : Int) = (10773520710351647329 : Int) * 278160211121 * 278160211121 := rfl
  have hBridge36 : (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) = N3.frac (10773520710351647329) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G021082P01LogY ^ 2) = (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogY) := pow_two q11EdgeS002G021082P01LogY
  have hBridge38 : (q11EdgeS002G021082P01LogY ^ 2) = N3.frac (10773520710351647329) (77373103050879292076641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77373103050879292076641 - (10773520710351647329 : Int) * 1) * (77373103050879292076641 : Int) = (77362329530168940429312 : Int) * 1 * 77373103050879292076641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G021082P01LogY ^ 2)) = N3.frac (77362329530168940429312) (77373103050879292076641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (59680863054250461614090699569346783419002853686632161341251296091274750695700395967540223605858786080138312344197939643193329345424549548777117995761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77373103050879292076641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59672553021580532126599004465568975915732997253820966730373145115792789573128323468001287848318541220303674492722428690679119774415663211991533617152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77362329530168940429312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5132450039922615055836309107605076689748102147325654979578365199003147920274835644105242001024293605074737342254893085119217 : Int) * 77373103050879292076641 * (59672553021580532126599004465568975915732997253820966730373145115792789573128323468001287848318541220303674492722428690679119774415663211991533617152 : Int) = (5132450039922615055836309107605076689748102147325654979578365199003147920274835644105242001024293605074737342254893085119217 : Int) * 59680863054250461614090699569346783419002853686632161341251296091274750695700395967540223605858786080138312344197939643193329345424549548777117995761 * (77362329530168940429312 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogP6) / ((1 : Rat) - (q11EdgeS002G021082P01LogY ^ 2))) = N3.frac (5132450039922615055836309107605076689748102147325654979578365199003147920274835644105242001024293605074737342254893085119217) (59672553021580532126599004465568975915732997253820966730373145115792789573128323468001287848318541220303674492722428690679119774415663211991533617152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59672553021580532126599004465568975915732997253820966730373145115792789573128323468001287848318541220303674492722428690679119774415663211991533617152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (29836276510790266063299502232784487957866498626910483365186572557896394786564161734000643924159270610151837246361214345339559887207831605995766808576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5132450039922615055836309107605076689748102147325654979578365199003147920274835644105242001024293605074737342254893085119217 : Int) * (29836276510790266063299502232784487957866498626910483365186572557896394786564161734000643924159270610151837246361214345339559887207831605995766808576 : Int) = (5132450039922615055836309107605076689748102147325654979578365199003147920274835644105242001024293605074737342254893085119217 : Int) * 1 * 59672553021580532126599004465568975915732997253820966730373145115792789573128323468001287848318541220303674492722428690679119774415663211991533617152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogP6) / ((1 : Rat) - (q11EdgeS002G021082P01LogY ^ 2)))) = N3.frac (5132450039922615055836309107605076689748102147325654979578365199003147920274835644105242001024293605074737342254893085119217) (29836276510790266063299502232784487957866498626910483365186572557896394786564161734000643924159270610151837246361214345339559887207831605995766808576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G021082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G021082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G021082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G021082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1125770061193 : Int) * 137438953472 - (140721257649 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G021082P01LogUp - q11EdgeS002G021082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1125770061192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (140721257649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1125770061192 : Int) = (1 : Int) * 1099511627776 * (140721257649 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G021082P01LogUp - q11EdgeS002G021082P01LogDown) / q11EdgeS002G021082P01LogDown) = N3.frac (1) (1125770061192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (29836276510790266063299502232784487957866498626910483365186572557896394786564161734000643924159270610151837246361214345339559887207831605995766808576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4922985624280393900444417868409440513047972273440229755255784472052905139783086686110106247486279650675053145649600366981027381389292214989301523415040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((63078635684408378814767415441533593436995173888193571021797085010890225407712760125150184678313266724538842997230443055921183832 : Int) * 29836276510790266063299502232784487957866498626910483365186572557896394786564161734000643924159270610151837246361214345339559887207831605995766808576 - (5132450039922615055836309107605076689748102147325654979578365199003147920274835644105242001024293605074737342254893085119217 : Int) * 2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265) * (4922985624280393900444417868409440513047972273440229755255784472052905139783086686110106247486279650675053145649600366981027381389292214989301523415040 : Int) = (116188338098349395637000267863744104123944055548735303450814487219871739331188919742680166189058662555989866376335144544441989268237467299312701835947 : Int) * 2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265 * 29836276510790266063299502232784487957866498626910483365186572557896394786564161734000643924159270610151837246361214345339559887207831605995766808576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogP6) / ((1 : Rat) - (q11EdgeS002G021082P01LogY ^ 2))))) = N3.frac (116188338098349395637000267863744104123944055548735303450814487219871739331188919742680166189058662555989866376335144544441989268237467299312701835947) (4922985624280393900444417868409440513047972273440229755255784472052905139783086686110106247486279650675053145649600366981027381389292214989301523415040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G021082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4922985624280393900444417868409440513047972273440229755255784472052905139783086686110106247486279650675053145649600366981027381389292214989301523415040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (469492494991340055508081232872909594826504924148581481481150099950113786676701229678164124249103512828355135502777134607413042200974675654344704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((116188338098349395637000267863744104123944055548735303450814487219871739331188919742680166189058662555989866376335144544441989268237467299312701835947 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4922985624280393900444417868409440513047972273440229755255784472052905139783086686110106247486279650675053145649600366981027381389292214989301523415040) * (469492494991340055508081232872909594826504924148581481481150099950113786676701229678164124249103512828355135502777134607413042200974675654344704000000000000000000000 : Int) = (661935381785635369843268813459868600119761461553602955922884142010396250972075417658557035209137489073608923893880966441301323413558815365986047495961412899121102011 : Int) * 4922985624280393900444417868409440513047972273440229755255784472052905139783086686110106247486279650675053145649600366981027381389292214989301523415040 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogP6) / ((1 : Rat) - (q11EdgeS002G021082P01LogY ^ 2))))) + ((q11EdgeS002G021082P01LogK : Rat) * L2.lo)) = N3.frac (661935381785635369843268813459868600119761461553602955922884142010396250972075417658557035209137489073608923893880966441301323413558815365986047495961412899121102011) (469492494991340055508081232872909594826504924148581481481150099950113786676701229678164124249103512828355135502777134607413042200974675654344704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (29836276510790266063299502232784487957866498626910483365186572557896394786564161734000643924159270610151837246361214345339559887207831605995766808576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4922985624280393900444417868409440513047972273440229755255784472052905139783086686110106247486279650675053145649600366981027381389292214989301523415040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((63078635684408378814767415441533593436995173888193571021797085010890225407712760125150184678313266724538842997230443055921183832 : Int) * 29836276510790266063299502232784487957866498626910483365186572557896394786564161734000643924159270610151837246361214345339559887207831605995766808576 + (5132450039922615055836309107605076689748102147325654979578365199003147920274835644105242001024293605074737342254893085119217 : Int) * 2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265) * (4922985624280393900444417868409440513047972273440229755255784472052905139783086686110106247486279650675053145649600366981027381389292214989301523415040 : Int) = (116188338098349395637001961572257278586912481530740813126122104093580356797332180603195837227872353251752421106195482561331663931560411414030791177557 : Int) * 2672688341670791705576585027933884976031962224758600585437392311779237709291868686098607385706053430811750757247972283903112922265 * 29836276510790266063299502232784487957866498626910483365186572557896394786564161734000643924159270610151837246361214345339559887207831605995766808576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogP6) / ((1 : Rat) - (q11EdgeS002G021082P01LogY ^ 2))))) = N3.frac (116188338098349395637001961572257278586912481530740813126122104093580356797332180603195837227872353251752421106195482561331663931560411414030791177557) (4922985624280393900444417868409440513047972273440229755255784472052905139783086686110106247486279650675053145649600366981027381389292214989301523415040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4922985624280393900444417868409440513047972273440229755255784472052905139783086686110106247486279650675053145649600366981027381389292214989301523415040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1125770061192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (703283660611484842920631124058491501863996039062889965036540638864700734254726669444300892498039950096436163664228623854432483055613173569900217630720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((116188338098349395637001961572257278586912481530740813126122104093580356797332180603195837227872353251752421106195482561331663931560411414030791177557 : Int) * 1125770061192 + (1 : Int) * 4922985624280393900444417868409440513047972273440229755255784472052905139783086686110106247486279650675053145649600366981027381389292214989301523415040) * (703283660611484842920631124058491501863996039062889965036540638864700734254726669444300892498039950096436163664228623854432483055613173569900217630720 : Int) = (16598334014674627078476553659921352370556982119209668357121965401623319206944796496141910424418227800740226544670922990932184693443503520846475759811 : Int) * 4922985624280393900444417868409440513047972273440229755255784472052905139783086686110106247486279650675053145649600366981027381389292214989301523415040 * 1125770061192 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogP6) / ((1 : Rat) - (q11EdgeS002G021082P01LogY ^ 2))))) + ((q11EdgeS002G021082P01LogUp - q11EdgeS002G021082P01LogDown) / q11EdgeS002G021082P01LogDown)) = N3.frac (16598334014674627078476553659921352370556982119209668357121965401623319206944796496141910424418227800740226544670922990932184693443503520846475759811) (703283660611484842920631124058491501863996039062889965036540638864700734254726669444300892498039950096436163664228623854432483055613173569900217630720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G021082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (703283660611484842920631124058491501863996039062889965036540638864700734254726669444300892498039950096436163664228623854432483055613173569900217630720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (67070356427334293644011604696129942118072132021225925925878585707159112382385889954023446321300501832622162214682447801059006028710667950620672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((16598334014674627078476553659921352370556982119209668357121965401623319206944796496141910424418227800740226544670922990932184693443503520846475759811 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 703283660611484842920631124058491501863996039062889965036540638864700734254726669444300892498039950096436163664228623854432483055613173569900217630720) * (67070356427334293644011604696129942118072132021225925925878585707159112382385889954023446321300501832622162214682447801059006028710667950620672000000000000000000000 : Int) = (94562197398007487291743904828060939280137111093287590397059261268415513000772827095873833173697343865120716663644452208995453628459995023081868589084637905544099667 : Int) * 703283660611484842920631124058491501863996039062889965036540638864700734254726669444300892498039950096436163664228623854432483055613173569900217630720 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogP6) / ((1 : Rat) - (q11EdgeS002G021082P01LogY ^ 2))))) + ((q11EdgeS002G021082P01LogUp - q11EdgeS002G021082P01LogDown) / q11EdgeS002G021082P01LogDown)) + ((q11EdgeS002G021082P01LogK : Rat) * L2.hi)) = N3.frac (94562197398007487291743904828060939280137111093287590397059261268415513000772827095873833173697343865120716663644452208995453628459995023081868589084637905544099667) (67070356427334293644011604696129942118072132021225925925878585707159112382385889954023446321300501832622162214682447801059006028710667950620672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (469492494991340055508081232872909594826504924148581481481150099950113786676701229678164124249103512828355135502777134607413042200974675654344704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1550196556652 : Int) * 469492494991340055508081232872909594826504924148581481481150099950113786676701229678164124249103512828355135502777134607413042200974675654344704000000000000000000000 ≤ (661935381785635369843268813459868600119761461553602955922884142010396250972075417658557035209137489073608923893880966441301323413558815365986047495961412899121102011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120256382942201524908819536208946378581372522043733523075897939259344189530884794255944515875721627994770846088446208678168354551865161316810874797486151865557057536 rfl
  have hInt114 : (661935381785635369843268813459868600119761461553602955922884142010396250972075417658557035209137489073608923893880966441301323413558815365986047495961412899121102011 : Int) * 1099511627776 < ((1550196556652 : Int)+1) * 469492494991340055508081232872909594826504924148581481481150099950113786676701229678164124249103512828355135502777134607413042200974675654344704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349236112049138530599261696663963216245132402104847958405252160690769597145816435422219608373381884833584289414330925929244687649109514337533829202513848134442942463 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogP6) / ((1 : Rat) - (q11EdgeS002G021082P01LogY ^ 2))))) + ((q11EdgeS002G021082P01LogK : Rat) * L2.lo))) = N3.frac (1550196556652) 1099511627776 := root129_rdn_cert (1550196556652 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (67070356427334293644011604696129942118072132021225925925878585707159112382385889954023446321300501832622162214682447801059006028710667950620672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1550196556654 : Int)-1) * 67070356427334293644011604696129942118072132021225925925878585707159112382385889954023446321300501832622162214682447801059006028710667950620672000000000000000000000 < (94562197398007487291743904828060939280137111093287590397059261268415513000772827095873833173697343865120716663644452208995453628459995023081868589084637905544099667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15615076492201229714068083139436060663934026702750053784014129843359410753506155428416871694694558407064387785347456229529133665794055935243873360344359815549550591 rfl
  have hInt118 : (94562197398007487291743904828060939280137111093287590397059261268415513000772827095873833173697343865120716663644452208995453628459995023081868589084637905544099667 : Int) * 1099511627776 ≤ (1550196556654 : Int) * 67070356427334293644011604696129942118072132021225925925878585707159112382385889954023446321300501832622162214682447801059006028710667950620672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51455279935133063929943521556693881454138105318475872141864455863799701628879734525606574626605943425557774429334991571529872362916612015376798639655640184450449408 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogP6) / ((1 : Rat) - (q11EdgeS002G021082P01LogY ^ 2))))) + ((q11EdgeS002G021082P01LogUp - q11EdgeS002G021082P01LogDown) / q11EdgeS002G021082P01LogDown)) + ((q11EdgeS002G021082P01LogK : Rat) * L2.hi))) = N3.frac (1550196556654) 1099511627776 := root129_rup_cert (1550196556654 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G021082P01LogPositive.lo = N3.frac (387549139163) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G021082P01LogPositive.hi = N3.frac (775098278327) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1550196556652 : Int) * 274877906944 = (387549139163 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogP6) / ((1 : Rat) - (q11EdgeS002G021082P01LogY ^ 2))))) + ((q11EdgeS002G021082P01LogK : Rat) * L2.lo))) = q11EdgeS002G021082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1550196556654 : Int) * 549755813888 = (775098278327 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P01LogY * q11EdgeS002G021082P01LogP6) / ((1 : Rat) - (q11EdgeS002G021082P01LogY ^ 2))))) + ((q11EdgeS002G021082P01LogUp - q11EdgeS002G021082P01LogDown) / q11EdgeS002G021082P01LogDown)) + ((q11EdgeS002G021082P01LogK : Rat) * L2.hi))) = q11EdgeS002G021082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G021082P01LogValue : QI := ⟨((387549139163 : Rat) / 274877906944), ((775098278327 : Rat) / 549755813888)⟩
theorem q11EdgeS002G021082P01LogValue_exact : logI q11EdgeS002G021082P01LogArgument = q11EdgeS002G021082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082P01LogArgument q11EdgeS002G021082P01LogK q11EdgeS002G021082P01LogPositive q11EdgeS002G021082P01LogValue q11EdgeS002G021082P01LogK_exact q11EdgeS002G021082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P01LogArgument = N3.frac (25909517672635580212931488290956250364546529) (6326295425052111786808718322937689006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6326295425052111786808718322937689006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6326295425052111786808718322937689006249999 rfl
  have hInt7 : (0 : Int) * 6326295425052111786808718322937689006250000 < (25909517672635580212931488290956250364546529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25909517672635580212931488290956250364546528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P01LogPositive.lo = N3.frac (387549139163) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G021082P01LogPositive.hi = N3.frac (775098278327) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G021082P01LogValue.lo = N3.frac (387549139163) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G021082P01LogValue.hi = N3.frac (775098278327) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (387549139163 : Int) * 274877906944 = (387549139163 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G021082P01LogPositive.lo = q11EdgeS002G021082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (775098278327 : Int) * 549755813888 = (775098278327 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G021082P01LogPositive.hi = q11EdgeS002G021082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082P01AtanMagnitude : Rat := ((5070510237881812251023 : Rat) / 446591088325000000000)
def q11EdgeS002G021082P01AtanReduced : Rat := ((446591088325000000000 : Rat) / 5070510237881812251023)
def q11EdgeS002G021082P01AtanRatio : Rat := ((446591088325000000000 : Rat) / 5070510237881812251023)
def q11EdgeS002G021082P01AtanDown : Rat := ((6052547863 : Rat) / 68719476736)
def q11EdgeS002G021082P01AtanUp : Rat := ((96840765809 : Rat) / 1099511627776)
def q11EdgeS002G021082P01AtanIndex : Nat := 0
theorem q11EdgeS002G021082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082P01AtanArgument = q11EdgeS002G021082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082P01AtanArgument = N3.frac (5070510237881812251023) (446591088325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (446591088325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446591088324999999999 rfl
  have hInt5 : (0 : Int) * 446591088325000000000 ≤ (5070510237881812251023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5070510237881812251023 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082P01AtanMagnitude = N3.frac (5070510237881812251023) (446591088325000000000) := rfl
  have hInt8 : (446591088325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (446591088325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5070510237881812251023 : Int) * 446591088325000000000 = (5070510237881812251023 : Int) * 446591088325000000000 := rfl
  have hBridge11 : q11EdgeS002G021082P01AtanArgument = q11EdgeS002G021082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082P01AtanMagnitude = q11EdgeS002G021082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G021082P01AtanMagnitude = N3.frac (5070510237881812251023) (446591088325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (446591088325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446591088324999999999 rfl
  have hInt5 : (1 : Int) * 446591088325000000000 < (5070510237881812251023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4623919149556812251022 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (446591088325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5070510237881812251023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5070510237881812251023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 446591088325000000000 * (5070510237881812251023 : Int) = (446591088325000000000 : Int) * 1 * (5070510237881812251023 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082P01AtanMagnitude) = N3.frac (446591088325000000000) (5070510237881812251023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082P01AtanReduced = N3.frac (446591088325000000000) (5070510237881812251023) := rfl
  have hInt14 : (5070510237881812251023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5070510237881812251023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (446591088325000000000 : Int) * 5070510237881812251023 = (446591088325000000000 : Int) * 5070510237881812251023 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082P01AtanMagnitude) = q11EdgeS002G021082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082P01AtanIndex_exact : atIdx q11EdgeS002G021082P01AtanReduced = q11EdgeS002G021082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G021082P01AtanReduced = N3.frac (446591088325000000000) (5070510237881812251023) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5070510237881812251023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5070510237881812251022 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (446591088325000000000 : Int) * 8 < (1 : Int) * 5070510237881812251023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1497781531281812251022 rfl
  have hBridge13 : q11EdgeS002G021082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G021082P01AtanIndex]
theorem q11EdgeS002G021082P01AtanRatio_exact : (q11EdgeS002G021082P01AtanReduced - (q11EdgeS002G021082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082P01AtanReduced * ((q11EdgeS002G021082P01AtanIndex : Rat) / 4)) = q11EdgeS002G021082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G021082P01AtanReduced = N3.frac (446591088325000000000) (5070510237881812251023) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G021082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G021082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5070510237881812251023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5070510237881812251023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((446591088325000000000 : Int) * 1 - (0 : Int) * 5070510237881812251023) * (5070510237881812251023 : Int) = (446591088325000000000 : Int) * 5070510237881812251023 * 1 := rfl
  have hBridge16 : (q11EdgeS002G021082P01AtanReduced - ((q11EdgeS002G021082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (446591088325000000000) (5070510237881812251023) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5070510237881812251023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (446591088325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5070510237881812251023 * 1 := rfl
  have hBridge22 : (q11EdgeS002G021082P01AtanReduced * ((q11EdgeS002G021082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082P01AtanReduced * ((q11EdgeS002G021082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5070510237881812251023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5070510237881812251023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (446591088325000000000 : Int) * 1 * (5070510237881812251023 : Int) = (446591088325000000000 : Int) * 5070510237881812251023 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P01AtanReduced - ((q11EdgeS002G021082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P01AtanReduced * ((q11EdgeS002G021082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (446591088325000000000) (5070510237881812251023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082P01AtanRatio = N3.frac (446591088325000000000) (5070510237881812251023) := rfl
  have hInt35 : (5070510237881812251023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5070510237881812251023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (446591088325000000000 : Int) * 5070510237881812251023 = (446591088325000000000 : Int) * 5070510237881812251023 := rfl
  have hBridge38 : ((q11EdgeS002G021082P01AtanReduced - ((q11EdgeS002G021082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P01AtanReduced * ((q11EdgeS002G021082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082P01AtanDown_exact : rdn q11EdgeS002G021082P01AtanRatio = q11EdgeS002G021082P01AtanDown := by
  have hBridge1 : q11EdgeS002G021082P01AtanRatio = N3.frac (446591088325000000000) (5070510237881812251023) := rfl
  have hInt2 : 0 < (5070510237881812251023 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96840765808 : Int) * 5070510237881812251023 ≤ (446591088325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 697189131256348578416 rfl
  have hInt4 : (446591088325000000000 : Int) * 1099511627776 < ((96840765808 : Int)+1) * 5070510237881812251023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4373321106625463672606 rfl
  have hBridge5 : (rdn q11EdgeS002G021082P01AtanRatio) = N3.frac (96840765808) 1099511627776 := root129_rdn_cert (96840765808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96840765808 : Int) * 68719476736 = (6052547863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082P01AtanRatio) = q11EdgeS002G021082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082P01AtanUp_exact : rup q11EdgeS002G021082P01AtanRatio = q11EdgeS002G021082P01AtanUp := by
  have hBridge1 : q11EdgeS002G021082P01AtanRatio = N3.frac (446591088325000000000) (5070510237881812251023) := rfl
  have hInt2 : 0 < (5070510237881812251023 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96840765809 : Int)-1) * 5070510237881812251023 < (446591088325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697189131256348578415 rfl
  have hInt4 : (446591088325000000000 : Int) * 1099511627776 ≤ (96840765809 : Int) * 5070510237881812251023 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4373321106625463672607 rfl
  have hBridge5 : (rup q11EdgeS002G021082P01AtanRatio) = N3.frac (96840765809) 1099511627776 := root129_rup_cert (96840765809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P01AtanUp = N3.frac (96840765809) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96840765809 : Int) * 1099511627776 = (96840765809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082P01AtanRatio) = q11EdgeS002G021082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082P01AtanH0 : Rat := ((8116754957589918200127660188718523418709883449877155761840282021565224986098059369801887492998664198290925291093 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G021082P01AtanH1 : Rat := ((571749510629555441758446452650316577856870922114051474036450824652487326700642318147424763 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G021082P01AtanH2 : Rat := ((72579451959249397500201916376299750108003636461517715270605563136693 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G021082P01AtanH3 : Rat := ((2194537625935948784486704598157264107862267679 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G021082P01AtanH4 : Rat := ((51616331290860944549735 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G021082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P01AtanP1 : Rat := ((36633335633905866769 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G021082P01AtanP2 : Rat := ((1342001279666397353464937154157178499361 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G021082P01AtanP3 : Rat := ((49161983299150306884629243033945214778007207235885417634609 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G021082P01AtanP4 : Rat := ((1800967434626248042788406917772179813247085318599141147216493397849375877408321 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G021082P01AtanP5 : Rat := ((65975444498397767014056153857240603653967269240742235607749205953948745114492531054736608837984849 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G021082P01AtanP6 : Rat := ((2416900601905933692504757723843220426570534598980216319276304649532074846018193015128311570155319506779906596634582881 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G021082P01AtanH6_exact : hsum (-q11EdgeS002G021082P01AtanDown ^ 2) 6 0 = q11EdgeS002G021082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge8 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (-36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082P01AtanH5_exact : hsum (-q11EdgeS002G021082P01AtanDown ^ 2) 5 1 = q11EdgeS002G021082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge8 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (-36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-36633335633905866769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH6)) = q11EdgeS002G021082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P01AtanDown ^ 2) 5 0 q11EdgeS002G021082P01AtanH6 q11EdgeS002G021082P01AtanH5 q11EdgeS002G021082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9dd0bf1cefdcca70 : q11EdgeS002G021082P01AtanH4 = N3.frac (51616331290860944549735) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanH4_exact : hsum (-q11EdgeS002G021082P01AtanDown ^ 2) 4 2 = q11EdgeS002G021082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge8 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (-36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P01AtanH4 = N3.frac (51616331290860944549735) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9dd0bf1cefdcca70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-36633335633905866769 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-36633335633905866769 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH5) = N3.frac (-36633335633905866769) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-36633335633905866769 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51616331290860944549735 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH5)) = N3.frac (51616331290860944549735) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51616331290860944549735 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51616331290860944549735 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH5)) = q11EdgeS002G021082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P01AtanDown ^ 2) 4 1 q11EdgeS002G021082P01AtanH5 q11EdgeS002G021082P01AtanH4 q11EdgeS002G021082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_52dcb60af5c58c46 : q11EdgeS002G021082P01AtanH3 = N3.frac (2194537625935948784486704598157264107862267679) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanH3_exact : hsum (-q11EdgeS002G021082P01AtanDown ^ 2) 3 3 = q11EdgeS002G021082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge8 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (-36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P01AtanH3 = N3.frac (2194537625935948784486704598157264107862267679) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_52dcb60af5c58c46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P01AtanH4 = N3.frac (51616331290860944549735) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9dd0bf1cefdcca70
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-36633335633905866769 : Int) * (51616331290860944549735 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-1890878388368986646475930119274811604256215 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH4) = N3.frac (-1890878388368986646475930119274811604256215) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-1890878388368986646475930119274811604256215 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2194537625935948784486704598157264107862267679 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH4)) = N3.frac (2194537625935948784486704598157264107862267679) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2194537625935948784486704598157264107862267679 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2194537625935948784486704598157264107862267679 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH4)) = q11EdgeS002G021082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P01AtanDown ^ 2) 3 2 q11EdgeS002G021082P01AtanH4 q11EdgeS002G021082P01AtanH3 q11EdgeS002G021082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a04647d9bcedbfc1 : q11EdgeS002G021082P01AtanH2 = N3.frac (72579451959249397500201916376299750108003636461517715270605563136693) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanH2_exact : hsum (-q11EdgeS002G021082P01AtanDown ^ 2) 2 4 = q11EdgeS002G021082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge8 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (-36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P01AtanH2 = N3.frac (72579451959249397500201916376299750108003636461517715270605563136693) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a04647d9bcedbfc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P01AtanH3 = N3.frac (2194537625935948784486704598157264107862267679) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_52dcb60af5c58c46
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-36633335633905866769 : Int) * (2194537625935948784486704598157264107862267679 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-80393233412146576291055361696771897798132930212563765726388859151 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH3) = N3.frac (-80393233412146576291055361696771897798132930212563765726388859151) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-80393233412146576291055361696771897798132930212563765726388859151 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72579451959249397500201916376299750108003636461517715270605563136693 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH3)) = N3.frac (72579451959249397500201916376299750108003636461517715270605563136693) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72579451959249397500201916376299750108003636461517715270605563136693 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72579451959249397500201916376299750108003636461517715270605563136693 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH3)) = q11EdgeS002G021082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P01AtanDown ^ 2) 2 3 q11EdgeS002G021082P01AtanH3 q11EdgeS002G021082P01AtanH2 q11EdgeS002G021082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9faa5fdcc5e53fcb : q11EdgeS002G021082P01AtanH1 = N3.frac (571749510629555441758446452650316577856870922114051474036450824652487326700642318147424763) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanH1_exact : hsum (-q11EdgeS002G021082P01AtanDown ^ 2) 1 5 = q11EdgeS002G021082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge8 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (-36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P01AtanH1 = N3.frac (571749510629555441758446452650316577856870922114051474036450824652487326700642318147424763) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_9faa5fdcc5e53fcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P01AtanH2 = N3.frac (72579451959249397500201916376299750108003636461517715270605563136693) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a04647d9bcedbfc1
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-36633335633905866769 : Int) * (72579451959249397500201916376299750108003636461517715270605563136693 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-2658827423748129931020043959261492459155932056885139607285068659111892348833730593254917 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH2) = N3.frac (-2658827423748129931020043959261492459155932056885139607285068659111892348833730593254917) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-2658827423748129931020043959261492459155932056885139607285068659111892348833730593254917 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (571749510629555441758446452650316577856870922114051474036450824652487326700642318147424763 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH2)) = N3.frac (571749510629555441758446452650316577856870922114051474036450824652487326700642318147424763) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (571749510629555441758446452650316577856870922114051474036450824652487326700642318147424763 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (571749510629555441758446452650316577856870922114051474036450824652487326700642318147424763 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH2)) = q11EdgeS002G021082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P01AtanDown ^ 2) 1 4 q11EdgeS002G021082P01AtanH2 q11EdgeS002G021082P01AtanH1 q11EdgeS002G021082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dac77319ccb14b4c : q11EdgeS002G021082P01AtanH0 = N3.frac (8116754957589918200127660188718523418709883449877155761840282021565224986098059369801887492998664198290925291093) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanH0_exact : hsum (-q11EdgeS002G021082P01AtanDown ^ 2) 0 6 = q11EdgeS002G021082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge8 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (-36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P01AtanH0 = N3.frac (8116754957589918200127660188718523418709883449877155761840282021565224986098059369801887492998664198290925291093) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_dac77319ccb14b4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P01AtanH1 = N3.frac (571749510629555441758446452650316577856870922114051474036450824652487326700642318147424763) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_9faa5fdcc5e53fcb
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-36633335633905866769 : Int) * (571749510629555441758446452650316577856870922114051474036450824652487326700642318147424763 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-20945091721413934509390079156529381146856582090172590160481194793879285924058886799829536404559357714729400747 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH1) = N3.frac (-20945091721413934509390079156529381146856582090172590160481194793879285924058886799829536404559357714729400747) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-20945091721413934509390079156529381146856582090172590160481194793879285924058886799829536404559357714729400747 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8116754957589918200127660188718523418709883449877155761840282021565224986098059369801887492998664198290925291093 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH1)) = N3.frac (8116754957589918200127660188718523418709883449877155761840282021565224986098059369801887492998664198290925291093) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8116754957589918200127660188718523418709883449877155761840282021565224986098059369801887492998664198290925291093 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8116754957589918200127660188718523418709883449877155761840282021565224986098059369801887492998664198290925291093 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P01AtanDown ^ 2)) * q11EdgeS002G021082P01AtanH1)) = q11EdgeS002G021082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P01AtanDown ^ 2) 0 5 q11EdgeS002G021082P01AtanH1 q11EdgeS002G021082P01AtanH0 q11EdgeS002G021082P01AtanH1_exact hBridge33
theorem q11EdgeS002G021082P01AtanP0_exact : (q11EdgeS002G021082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G021082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9efb59a79641e98f : q11EdgeS002G021082P01AtanP1 = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanP1_exact : (q11EdgeS002G021082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G021082P01AtanP1 = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9efb59a79641e98f
  have hBridge2 : q11EdgeS002G021082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge10 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (36633335633905866769 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P01AtanP0 * (q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36633335633905866769 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (36633335633905866769 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P01AtanP0 * (q11EdgeS002G021082P01AtanDown ^ 2)) = q11EdgeS002G021082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P01AtanDown ^ 2) 0 q11EdgeS002G021082P01AtanP0 q11EdgeS002G021082P01AtanP1 q11EdgeS002G021082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_65d48fb2b3c2fb29 : q11EdgeS002G021082P01AtanP2 = N3.frac (1342001279666397353464937154157178499361) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanP2_exact : (q11EdgeS002G021082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G021082P01AtanP2 = N3.frac (1342001279666397353464937154157178499361) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_65d48fb2b3c2fb29
  have hBridge2 : q11EdgeS002G021082P01AtanP1 = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9efb59a79641e98f
  have hBridge3 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge10 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36633335633905866769 : Int) * (36633335633905866769 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1342001279666397353464937154157178499361 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P01AtanP1 * (q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (1342001279666397353464937154157178499361) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1342001279666397353464937154157178499361 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1342001279666397353464937154157178499361 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P01AtanP1 * (q11EdgeS002G021082P01AtanDown ^ 2)) = q11EdgeS002G021082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P01AtanDown ^ 2) 1 q11EdgeS002G021082P01AtanP1 q11EdgeS002G021082P01AtanP2 q11EdgeS002G021082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f9058c083cf9cbe : q11EdgeS002G021082P01AtanP3 = N3.frac (49161983299150306884629243033945214778007207235885417634609) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanP3_exact : (q11EdgeS002G021082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G021082P01AtanP3 = N3.frac (49161983299150306884629243033945214778007207235885417634609) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_2f9058c083cf9cbe
  have hBridge2 : q11EdgeS002G021082P01AtanP2 = N3.frac (1342001279666397353464937154157178499361) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_65d48fb2b3c2fb29
  have hBridge3 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge10 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1342001279666397353464937154157178499361 : Int) * (36633335633905866769 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (49161983299150306884629243033945214778007207235885417634609 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P01AtanP2 * (q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (49161983299150306884629243033945214778007207235885417634609) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49161983299150306884629243033945214778007207235885417634609 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (49161983299150306884629243033945214778007207235885417634609 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P01AtanP2 * (q11EdgeS002G021082P01AtanDown ^ 2)) = q11EdgeS002G021082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P01AtanDown ^ 2) 2 q11EdgeS002G021082P01AtanP2 q11EdgeS002G021082P01AtanP3 q11EdgeS002G021082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_45569a30d2c40c0e : q11EdgeS002G021082P01AtanP4 = N3.frac (1800967434626248042788406917772179813247085318599141147216493397849375877408321) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanP4_exact : (q11EdgeS002G021082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G021082P01AtanP4 = N3.frac (1800967434626248042788406917772179813247085318599141147216493397849375877408321) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_45569a30d2c40c0e
  have hBridge2 : q11EdgeS002G021082P01AtanP3 = N3.frac (49161983299150306884629243033945214778007207235885417634609) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_2f9058c083cf9cbe
  have hBridge3 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge10 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49161983299150306884629243033945214778007207235885417634609 : Int) * (36633335633905866769 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (1800967434626248042788406917772179813247085318599141147216493397849375877408321 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P01AtanP3 * (q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (1800967434626248042788406917772179813247085318599141147216493397849375877408321) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1800967434626248042788406917772179813247085318599141147216493397849375877408321 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (1800967434626248042788406917772179813247085318599141147216493397849375877408321 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P01AtanP3 * (q11EdgeS002G021082P01AtanDown ^ 2)) = q11EdgeS002G021082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P01AtanDown ^ 2) 3 q11EdgeS002G021082P01AtanP3 q11EdgeS002G021082P01AtanP4 q11EdgeS002G021082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_462c76a652509643 : q11EdgeS002G021082P01AtanP5 = N3.frac (65975444498397767014056153857240603653967269240742235607749205953948745114492531054736608837984849) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanP5_exact : (q11EdgeS002G021082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G021082P01AtanP5 = N3.frac (65975444498397767014056153857240603653967269240742235607749205953948745114492531054736608837984849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_462c76a652509643
  have hBridge2 : q11EdgeS002G021082P01AtanP4 = N3.frac (1800967434626248042788406917772179813247085318599141147216493397849375877408321) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_45569a30d2c40c0e
  have hBridge3 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge10 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1800967434626248042788406917772179813247085318599141147216493397849375877408321 : Int) * (36633335633905866769 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (65975444498397767014056153857240603653967269240742235607749205953948745114492531054736608837984849 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P01AtanP4 * (q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (65975444498397767014056153857240603653967269240742235607749205953948745114492531054736608837984849) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65975444498397767014056153857240603653967269240742235607749205953948745114492531054736608837984849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (65975444498397767014056153857240603653967269240742235607749205953948745114492531054736608837984849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P01AtanP4 * (q11EdgeS002G021082P01AtanDown ^ 2)) = q11EdgeS002G021082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P01AtanDown ^ 2) 4 q11EdgeS002G021082P01AtanP4 q11EdgeS002G021082P01AtanP5 q11EdgeS002G021082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e40f929938a08c47 : q11EdgeS002G021082P01AtanP6 = N3.frac (2416900601905933692504757723843220426570534598980216319276304649532074846018193015128311570155319506779906596634582881) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanP6_exact : (q11EdgeS002G021082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G021082P01AtanP6 = N3.frac (2416900601905933692504757723843220426570534598980216319276304649532074846018193015128311570155319506779906596634582881) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_e40f929938a08c47
  have hBridge2 : q11EdgeS002G021082P01AtanP5 = N3.frac (65975444498397767014056153857240603653967269240742235607749205953948745114492531054736608837984849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_462c76a652509643
  have hBridge3 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6052547863 : Int) * (6052547863 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (36633335633905866769 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P01AtanDown ^ 2) = (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanDown) := pow_two q11EdgeS002G021082P01AtanDown
  have hBridge10 : (q11EdgeS002G021082P01AtanDown ^ 2) = N3.frac (36633335633905866769) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65975444498397767014056153857240603653967269240742235607749205953948745114492531054736608837984849 : Int) * (36633335633905866769 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (2416900601905933692504757723843220426570534598980216319276304649532074846018193015128311570155319506779906596634582881 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P01AtanP5 * (q11EdgeS002G021082P01AtanDown ^ 2)) = N3.frac (2416900601905933692504757723843220426570534598980216319276304649532074846018193015128311570155319506779906596634582881) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2416900601905933692504757723843220426570534598980216319276304649532074846018193015128311570155319506779906596634582881 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (2416900601905933692504757723843220426570534598980216319276304649532074846018193015128311570155319506779906596634582881 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P01AtanP5 * (q11EdgeS002G021082P01AtanDown ^ 2)) = q11EdgeS002G021082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P01AtanDown ^ 2) 5 q11EdgeS002G021082P01AtanP5 q11EdgeS002G021082P01AtanP6 q11EdgeS002G021082P01AtanP5_exact hBridge19
def q11EdgeS002G021082P01AtanSeries : QI := ⟨((3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537 : Rat) / (45045 * 2 ^ 468)), ((3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G021082P01AtanShifted : QI := ⟨((3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537 : Rat) / (45045 * 2 ^ 468)), ((3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G021082P01AtanPositive : QI := ⟨((971046958335439443393573917381206531255867054819421458074640626406862072122720842004888924030971132335344812648822256347541736668142267868443819811132805461517 : Rat) / (859165191650390625 * 2 ^ 468)), ((971046958336036922291090629614965116219257205632728384344181668528086339540713849360988943175523417975554830906331515739372614231316702527501939447545365023219 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G021082P01AtanValue : QI := ⟨((1630517312457 : Rat) / 1099511627776), ((1630517312459 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c100517ca360b15d : q11EdgeS002G021082P01AtanSeries.lo = N3.frac (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8aa478f4409217d2 : q11EdgeS002G021082P01AtanSeries.hi = N3.frac (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanSeries_exact : atser q11EdgeS002G021082P01AtanRatio = q11EdgeS002G021082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082P01AtanRatio q11EdgeS002G021082P01AtanDown q11EdgeS002G021082P01AtanUp q11EdgeS002G021082P01AtanH0 q11EdgeS002G021082P01AtanP6 q11EdgeS002G021082P01AtanSeries
    q11EdgeS002G021082P01AtanDown_exact q11EdgeS002G021082P01AtanUp_exact q11EdgeS002G021082P01AtanH0_exact q11EdgeS002G021082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P01AtanDown = N3.frac (6052547863) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G021082P01AtanUp = N3.frac (96840765809) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P01AtanH0 = N3.frac (8116754957589918200127660188718523418709883449877155761840282021565224986098059369801887492998664198290925291093) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_dac77319ccb14b4c
  have hBridge7 : q11EdgeS002G021082P01AtanP6 = N3.frac (2416900601905933692504757723843220426570534598980216319276304649532074846018193015128311570155319506779906596634582881) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_e40f929938a08c47
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (6052547863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6052547863 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G021082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6052547863 : Int) * (8116754957589918200127660188718523418709883449877155761840282021565224986098059369801887492998664198290925291093 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (49127047873055515032527476002418475626427959291533046718844535896941922404722013947141540879115492455220348122897590084259 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanH0) = N3.frac (49127047873055515032527476002418475626427959291533046718844535896941922404722013947141540879115492455220348122897590084259) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6052547863 : Int) * (2416900601905933692504757723843220426570534598980216319276304649532074846018193015128311570155319506779906596634582881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (14628406573149172697589370478780027939877437605825270262513523413062323559223468192836388864741753658842937682800247608292933303 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanP6) = N3.frac (14628406573149172697589370478780027939877437605825270262513523413062323559223468192836388864741753658842937682800247608292933303) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14628406573149172697589370478780027939877437605825270262513523413062323559223468192836388864741753658842937682800247608292933303 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (14628406573149172697589370478780027939877437605825270262513523413062323559223468192836388864741753658842937682800247608292933303 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanP6) / (13 : Rat)) = N3.frac (14628406573149172697589370478780027939877437605825270262513523413062323559223468192836388864741753658842937682800247608292933303) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((49127047873055515032527476002418475626427959291533046718844535896941922404722013947141540879115492455220348122897590084259 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (14628406573149172697589370478780027939877437605825270262513523413062323559223468192836388864741753658842937682800247608292933303 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanH0) - ((q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanP6) / (13 : Rat))) = N3.frac (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((49127047873055515032527476002418475626427959291533046718844535896941922404722013947141540879115492455220348122897590084259 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (14628406573149172697589370478780027939877437605825270262513523413062323559223468192836388864741753658842937682800247608292933303 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3015947015614698830517510376777979894602305952931286947788701655017117642653653279294085068204055948954652740691586320104676482740991508124441327 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanH0) + ((q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanP6) / (13 : Rat))) = N3.frac (3015947015614698830517510376777979894602305952931286947788701655017117642653653279294085068204055948954652740691586320104676482740991508124441327) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((96840765809 : Int) * 68719476736 - (6052547863 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G021082P01AtanUp - q11EdgeS002G021082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3015947015614698830517510376777979894602305952931286947788701655017117642653653279294085068204055948954652740691586320104676482740991508124441327 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanH0) + ((q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P01AtanUp - q11EdgeS002G021082P01AtanDown)) = N3.frac (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G021082P01AtanSeries.lo = N3.frac (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c100517ca360b15d
  have hBridge52 : q11EdgeS002G021082P01AtanSeries.hi = N3.frac (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8aa478f4409217d2
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanH0) - ((q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanP6) / (13 : Rat))) = q11EdgeS002G021082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanH0) + ((q11EdgeS002G021082P01AtanDown * q11EdgeS002G021082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P01AtanUp - q11EdgeS002G021082P01AtanDown)) = q11EdgeS002G021082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_20bdcc16373f35fb : q11EdgeS002G021082P01AtanShifted.lo = N3.frac (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f4d6331c9569213 : q11EdgeS002G021082P01AtanShifted.hi = N3.frac (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanShifted_exact : atanS q11EdgeS002G021082P01AtanReduced = q11EdgeS002G021082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082P01AtanReduced q11EdgeS002G021082P01AtanRatio q11EdgeS002G021082P01AtanIndex q11EdgeS002G021082P01AtanSeries q11EdgeS002G021082P01AtanShifted
    q11EdgeS002G021082P01AtanIndex_exact q11EdgeS002G021082P01AtanRatio_exact q11EdgeS002G021082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P01AtanSeries.lo = N3.frac (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c100517ca360b15d
  have hBridge5 : q11EdgeS002G021082P01AtanSeries.hi = N3.frac (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8aa478f4409217d2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G021082P01AtanSeries.lo) = N3.frac (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G021082P01AtanSeries.hi) = N3.frac (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G021082P01AtanShifted.lo = N3.frac (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_20bdcc16373f35fb
  have hBridge17 : q11EdgeS002G021082P01AtanShifted.hi = N3.frac (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6f4d6331c9569213
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G021082P01AtanSeries.lo) = q11EdgeS002G021082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G021082P01AtanSeries.hi) = q11EdgeS002G021082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G021082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3ad5b1bbdebf3d47 : q11EdgeS002G021082P01AtanPositive.lo = N3.frac (971046958335439443393573917381206531255867054819421458074640626406862072122720842004888924030971132335344812648822256347541736668142267868443819811132805461517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b8015b5fac27489 : q11EdgeS002G021082P01AtanPositive.hi = N3.frac (971046958336036922291090629614965116219257205632728384344181668528086339540713849360988943175523417975554830906331515739372614231316702527501939447545365023219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G021082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P01AtanPositive_exact : atanP q11EdgeS002G021082P01AtanMagnitude = q11EdgeS002G021082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082P01AtanMagnitude q11EdgeS002G021082P01AtanReduced q11EdgeS002G021082P01AtanShifted q11EdgeS002G021082P01AtanPositive
    q11EdgeS002G021082P01AtanReduced_exact q11EdgeS002G021082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P01AtanMagnitude = N3.frac (5070510237881812251023) (446591088325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (446591088325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446591088324999999999 rfl
  have hInt7 : (1 : Int) * 446591088325000000000 < (5070510237881812251023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4623919149556812251022 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082P01AtanShifted.lo = N3.frac (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_20bdcc16373f35fb
  have hBridge24 : q11EdgeS002G021082P01AtanShifted.hi = N3.frac (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6f4d6331c9569213
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3015947015645922557110428403115407311333487254286610524803777569424256205830849683496611169751514860735392982515435566879115588714250543359236847 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (971046958335439443393573917381206531255867054819421458074640626406862072122720842004888924030971132335344812648822256347541736668142267868443819811132805461517 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P01AtanShifted.hi) = N3.frac (971046958335439443393573917381206531255867054819421458074640626406862072122720842004888924030971132335344812648822256347541736668142267868443819811132805461517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3015947015614597455659958453011185600264888007337663597146093285894198423936400757391819649569479592779820080338730538546534677025066038096651537 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (971046958336036922291090629614965116219257205632728384344181668528086339540713849360988943175523417975554830906331515739372614231316702527501939447545365023219 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P01AtanShifted.lo) = N3.frac (971046958336036922291090629614965116219257205632728384344181668528086339540713849360988943175523417975554830906331515739372614231316702527501939447545365023219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082P01AtanPositive.lo = N3.frac (971046958335439443393573917381206531255867054819421458074640626406862072122720842004888924030971132335344812648822256347541736668142267868443819811132805461517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ad5b1bbdebf3d47
  have hBridge46 : q11EdgeS002G021082P01AtanPositive.hi = N3.frac (971046958336036922291090629614965116219257205632728384344181668528086339540713849360988943175523417975554830906331515739372614231316702527501939447545365023219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b8015b5fac27489
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (971046958335439443393573917381206531255867054819421458074640626406862072122720842004888924030971132335344812648822256347541736668142267868443819811132805461517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (971046958335439443393573917381206531255867054819421458074640626406862072122720842004888924030971132335344812648822256347541736668142267868443819811132805461517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P01AtanShifted.hi) = q11EdgeS002G021082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (971046958336036922291090629614965116219257205632728384344181668528086339540713849360988943175523417975554830906331515739372614231316702527501939447545365023219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (971046958336036922291090629614965116219257205632728384344181668528086339540713849360988943175523417975554830906331515739372614231316702527501939447545365023219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P01AtanShifted.lo) = q11EdgeS002G021082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082P01AtanValue_exact : atanI q11EdgeS002G021082P01AtanArgument = q11EdgeS002G021082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082P01AtanArgument q11EdgeS002G021082P01AtanMagnitude q11EdgeS002G021082P01AtanPositive q11EdgeS002G021082P01AtanValue
    q11EdgeS002G021082P01AtanMagnitude_exact q11EdgeS002G021082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P01AtanArgument = N3.frac (5070510237881812251023) (446591088325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (446591088325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446591088324999999999 rfl
  have hInt7 : (0 : Int) * 446591088325000000000 ≤ (5070510237881812251023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5070510237881812251023 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P01AtanPositive.lo = N3.frac (971046958335439443393573917381206531255867054819421458074640626406862072122720842004888924030971132335344812648822256347541736668142267868443819811132805461517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ad5b1bbdebf3d47
  have hBridge10 : q11EdgeS002G021082P01AtanPositive.hi = N3.frac (971046958336036922291090629614965116219257205632728384344181668528086339540713849360988943175523417975554830906331515739372614231316702527501939447545365023219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b8015b5fac27489
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1630517312457 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (971046958335439443393573917381206531255867054819421458074640626406862072122720842004888924030971132335344812648822256347541736668142267868443819811132805461517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4737398884031838539679671802233922247366754055108878103869570376522651396928875917091019578603072815788897837698523232743535983191918933067819506099596296192 rfl
  have hInt13 : (971046958335439443393573917381206531255867054819421458074640626406862072122720842004888924030971132335344812648822256347541736668142267868443819811132805461517 : Int) * 1099511627776 < ((1630517312457 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 650071607833880409156206146724069362751828747788095962403724950065315283264431313207474498009426523397902057877386676467577786624027024657332180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS002G021082P01AtanPositive.lo) = N3.frac (1630517312457) 1099511627776 := root129_rdn_cert (1630517312457 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1630517312459 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (971046958336036922291090629614965116219257205632728384344181668528086339540713849360988943175523417975554830906331515739372614231316702527501939447545365023219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6863387336529743147468624987432725353400036330190588742949236645296825826642819483972128999200929418782871426797309916901139185517679764390464283618725330943 rfl
  have hInt17 : (971046958336036922291090629614965116219257205632728384344181668528086339540713849360988943175523417975554830906331515739372614231316702527501939447545365023219 : Int) * 1099511627776 ≤ (1630517312459 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 647945619381382504548417193538870559645795465513014251764645283796541108834717369640593388588828666794908084288287889783420183421701263826009535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS002G021082P01AtanPositive.hi) = N3.frac (1630517312459) 1099511627776 := root129_rup_cert (1630517312459 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082P01AtanValue.lo = N3.frac (1630517312457) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G021082P01AtanValue.hi = N3.frac (1630517312459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1630517312457 : Int) * 1099511627776 = (1630517312457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082P01AtanPositive.lo) = q11EdgeS002G021082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1630517312459 : Int) * 1099511627776 = (1630517312459 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082P01AtanPositive.hi) = q11EdgeS002G021082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082P01 : EV := ⟨⟨((-364488725923 : Rat) / 1099511627776), ((-364488725919 : Rat) / 1099511627776)⟩, ⟨((387549139163 : Rat) / 549755813888), ((775098278327 : Rat) / 1099511627776)⟩, ⟨((1630517312457 : Rat) / 1099511627776), ((1630517312459 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G021082P01AtU_exact : edge q11EdgeS002G021082P01U q11EdgeS002G021082Y = q11EdgeS002G021082P01 := by
  refine q11Edge082_exact q11EdgeS002G021082P01U q11EdgeS002G021082Y q11EdgeS002G021082P01LogArgument q11EdgeS002G021082P01AtanArgument q11EdgeS002G021082P01LogValue q11EdgeS002G021082P01AtanValue q11EdgeS002G021082P01
    q11EdgeS002G021082P01LogArgument_exact q11EdgeS002G021082P01AtanArgument_exact q11EdgeS002G021082P01LogValue_exact q11EdgeS002G021082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P01U = N3.frac (5070510237881812251023) (2515212799158773322500) := rfl
  have hBridge5 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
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
  have hInt17 : 0 < (2515212799158773322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2515212799158773322499 rfl
  have hInt18 : (0 : Int) * 2515212799158773322500 ≤ (5070510237881812251023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5070510237881812251023 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082P01LogValue.lo = N3.frac (387549139163) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G021082P01LogValue.hi = N3.frac (775098278327) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (387549139163 : Int) * (549755813888 : Int) = (387549139163 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.lo) = N3.frac (387549139163) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (775098278327 : Int) * (1099511627776 : Int) = (775098278327 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.hi) = N3.frac (775098278327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082P01AtanValue.lo = N3.frac (1630517312457) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G021082P01AtanValue.hi = N3.frac (1630517312459) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((387549139163 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-162206674725 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.lo) - (1 : Rat)) = N3.frac (-162206674725) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55310114380121844385867576115200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5070510237881812251023 : Int) * (-162206674725 : Int) * (55310114380121844385867576115200 : Int) = (-32898824193835099711808312379747 : Int) * 2515212799158773322500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.lo) - (1 : Rat))) = N3.frac (-32898824193835099711808312379747) (55310114380121844385867576115200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (1630517312457 : Int) * (8642205371894038185291808768 : Int) = (2275545315946642843014140625 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082P01AtanValue.lo) = N3.frac (2275545315946642843014140625) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55310114380121844385867576115200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55310114380121844385867576115200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32898824193835099711808312379747 : Int) * 8642205371894038185291808768 + (2275545315946642843014140625 : Int) * 55310114380121844385867576115200) * (55310114380121844385867576115200 : Int) = (-18335334171776585516517812379747 : Int) * 55310114380121844385867576115200 * 8642205371894038185291808768 := rfl
  have hBridge57 : ((q11EdgeS002G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P01AtanValue.lo)) = N3.frac (-18335334171776585516517812379747) (55310114380121844385867576115200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((775098278327 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-324413349449 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.hi) - (1 : Rat)) = N3.frac (-324413349449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2765505719006092219293378805760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5070510237881812251023 : Int) * (-324413349449 : Int) * (2765505719006092219293378805760000 : Int) = (-1644941209686684475352533806736327 : Int) * 2515212799158773322500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1644941209686684475352533806736327) (2765505719006092219293378805760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (1630517312459 : Int) * (8642205371894038185291808768 : Int) = (2275545315949434037316171875 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082P01AtanValue.hi) = N3.frac (2275545315949434037316171875) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2765505719006092219293378805760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2765505719006092219293378805760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1644941209686684475352533806736327 : Int) * 8642205371894038185291808768 + (2275545315949434037316171875 : Int) * 2765505719006092219293378805760000) * (2765505719006092219293378805760000 : Int) = (-916766708582865583411358806736327 : Int) * 2765505719006092219293378805760000 * 8642205371894038185291808768 := rfl
  have hBridge77 : ((q11EdgeS002G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P01AtanValue.hi)) = N3.frac (-916766708582865583411358806736327) (2765505719006092219293378805760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55310114380121844385867576115200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-364488725923 : Int) * 55310114380121844385867576115200 ≤ (-18335334171776585516517812379747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39021638635977580271285649276928 rfl
  have hInt80 : (-18335334171776585516517812379747 : Int) * 1099511627776 < ((-364488725923 : Int)+1) * 55310114380121844385867576115200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16288475744144264114581926838271 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P01AtanValue.lo))) = N3.frac (-364488725923) 1099511627776 := root129_rdn_cert (-364488725923 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2765505719006092219293378805760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-364488725919 : Int)-1) * 2765505719006092219293378805760000 < (-916766708582865583411358806736327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211713929037859000741663497781247 rfl
  have hInt84 : (-916766708582865583411358806736327 : Int) * 1099511627776 ≤ (-364488725919 : Int) * 2765505719006092219293378805760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2553791789968233218551715307978752 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P01AtanValue.hi))) = N3.frac (-364488725919) 1099511627776 := root129_rup_cert (-364488725919 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082P01.g.lo = N3.frac (-364488725923) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-364488725923 : Int) * 1099511627776 = (-364488725923 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P01AtanValue.lo))) = q11EdgeS002G021082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082P01.g.hi = N3.frac (-364488725919) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-364488725919 : Int) * 1099511627776 = (-364488725919 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P01AtanValue.hi))) = q11EdgeS002G021082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082P01.l.lo = N3.frac (387549139163) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (387549139163 : Int) * 549755813888 = (387549139163 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.lo) = q11EdgeS002G021082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082P01.l.hi = N3.frac (775098278327) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (775098278327 : Int) * 1099511627776 = (775098278327 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P01LogValue.hi) = q11EdgeS002G021082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082P01.a.lo = N3.frac (1630517312457) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1630517312457 : Int) * 1099511627776 = (1630517312457 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G021082P01AtanValue.lo = q11EdgeS002G021082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082P01.a.hi = N3.frac (1630517312459) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1630517312459 : Int) * 1099511627776 = (1630517312459 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G021082P01AtanValue.hi = q11EdgeS002G021082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082P01_exact : edge (q11EdgeS002G021082X - pinnedEdge 1) q11EdgeS002G021082Y = q11EdgeS002G021082P01 := by
  rw [q11EdgeS002G021082P01U_exact]
  exact q11EdgeS002G021082P01AtU_exact

end Li2Lean.P0.Q11Data
end
