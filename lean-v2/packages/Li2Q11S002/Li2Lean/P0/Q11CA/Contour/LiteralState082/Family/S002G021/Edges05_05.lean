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
def q11EdgeS002G021082P05U : Rat := ((3812903838302425589773 : Rat) / 2515212799158773322500)
def q11EdgeS002G021082P05LogArgument : Rat := ((14737679280312677579306856734897546882191529 : Rat) / 6326295425052111786808718322937689006250000)
def q11EdgeS002G021082P05AtanArgument : Rat := ((3812903838302425589773 : Rat) / 446591088325000000000)
theorem q11EdgeS002G021082P05U_exact : q11EdgeS002G021082X - pinnedEdge 5 = q11EdgeS002G021082P05U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 32 - (28 : Int) * 5030425598317546645000) * (2515212799158773322500 : Int) = (3812903838302425589773 : Int) * 5030425598317546645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G021082X - pinnedEdge 5) = N3.frac (3812903838302425589773) (2515212799158773322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082P05U = N3.frac (3812903838302425589773) (2515212799158773322500) := rfl
  have hInt9 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3812903838302425589773 : Int) * 2515212799158773322500 = (3812903838302425589773 : Int) * 2515212799158773322500 := rfl
  have hBridge12 : (q11EdgeS002G021082X - pinnedEdge 5) = q11EdgeS002G021082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082P05LogArgument_exact : q11EdgeS002G021082P05U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082P05LogArgument := by
  have hBridge1 : q11EdgeS002G021082P05U = N3.frac (3812903838302425589773) (2515212799158773322500) := rfl
  have hInt2 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3812903838302425589773 : Int) * (3812903838302425589773 : Int) * (6326295425052111786808718322937689006250000 : Int) = (14538235680141369628001231734897546882191529 : Int) * 2515212799158773322500 * 2515212799158773322500 := rfl
  have hBridge6 : (q11EdgeS002G021082P05U * q11EdgeS002G021082P05U) = N3.frac (14538235680141369628001231734897546882191529) (6326295425052111786808718322937689006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05U ^ 2) = (q11EdgeS002G021082P05U * q11EdgeS002G021082P05U) := pow_two q11EdgeS002G021082P05U
  have hBridge8 : (q11EdgeS002G021082P05U ^ 2) = N3.frac (14538235680141369628001231734897546882191529) (6326295425052111786808718322937689006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14538235680141369628001231734897546882191529 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 6326295425052111786808718322937689006250000) * (6326295425052111786808718322937689006250000 : Int) = (14737679280312677579306856734897546882191529 : Int) * 6326295425052111786808718322937689006250000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082P05U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (14737679280312677579306856734897546882191529) (6326295425052111786808718322937689006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082P05LogArgument = N3.frac (14737679280312677579306856734897546882191529) (6326295425052111786808718322937689006250000) := rfl
  have hInt23 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14737679280312677579306856734897546882191529 : Int) * 6326295425052111786808718322937689006250000 = (14737679280312677579306856734897546882191529 : Int) * 6326295425052111786808718322937689006250000 := rfl
  have hBridge26 : ((q11EdgeS002G021082P05U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082P05AtanArgument_exact : q11EdgeS002G021082P05U / q11EdgeS002G021082Y = q11EdgeS002G021082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G021082P05U = N3.frac (3812903838302425589773) (2515212799158773322500) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (446591088325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3812903838302425589773 : Int) * 1006085119663509329 * (446591088325000000000 : Int) = (3812903838302425589773 : Int) * 2515212799158773322500 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082P05U / q11EdgeS002G021082Y) = N3.frac (3812903838302425589773) (446591088325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082P05AtanArgument = N3.frac (3812903838302425589773) (446591088325000000000) := rfl
  have hInt10 : (446591088325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (446591088325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3812903838302425589773 : Int) * 446591088325000000000 = (3812903838302425589773 : Int) * 446591088325000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082P05U / q11EdgeS002G021082Y) = q11EdgeS002G021082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082P05LogK : Int := 1
def q11EdgeS002G021082P05LogDown : Rat := ((40022064273 : Rat) / 34359738368)
def q11EdgeS002G021082P05LogUp : Rat := ((1280706056737 : Rat) / 1099511627776)
def q11EdgeS002G021082P05LogY : Rat := ((5662325905 : Rat) / 74381802641)
theorem q11EdgeS002G021082P05LogK_exact : logRed q11EdgeS002G021082P05LogArgument = q11EdgeS002G021082P05LogK := by
  have hBridge1 : q11EdgeS002G021082P05LogArgument = N3.frac (14737679280312677579306856734897546882191529) (6326295425052111786808718322937689006250000) := rfl
  have hInt2 : (6326295425052111786808718322937689006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1157034621119175186346894821715399824119431 : Int) * 14737679280312677579306856734897546882191529 + (2695417146462462956402881672121185315658226 : Int) * 6326295425052111786808718322937689006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082P05LogArgument.num = (14737679280312677579306856734897546882191529 : Int) ∧ q11EdgeS002G021082P05LogArgument.den = (6326295425052111786808718322937689006250000 : Nat) := N3.canonical hInt2 (-1157034621119175186346894821715399824119431) (2695417146462462956402881672121185315658226) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14737679280312677579306856734897546882191529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14737679280312677579306856734897546882191529 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14737679280312677579306856734897546882191529 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6326295425052111786808718322937689006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6326295425052111786808718322937689006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6326295425052111786808718322937689006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12652590850104223573617436645875378012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14737679280312677579306856734897546882191529 : Int) * 1 * (12652590850104223573617436645875378012500000 : Int) = (14737679280312677579306856734897546882191529 : Int) * 6326295425052111786808718322937689006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082P05LogArgument / pow2z (1 : Int)) = N3.frac (14737679280312677579306856734897546882191529) (12652590850104223573617436645875378012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12652590850104223573617436645875378012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12652590850104223573617436645875378012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14737679280312677579306856734897546882191529 : Int) * 3 ≤ (4 : Int) * 12652590850104223573617436645875378012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6397325559478861556549176378808871403425413 rfl
  have hBridge42 : (q11EdgeS002G021082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12652590850104223573617436645875378012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12652590850104223573617436645875378012499999 rfl
  have hInt45 : (2 : Int) * 12652590850104223573617436645875378012500000 ≤ (14737679280312677579306856734897546882191529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18907856140729585590685696912941884621574587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G021082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G021082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14737679280312677579306856734897546882191529 : Int) - (Nat.log2 6326295425052111786808718322937689006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G021082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G021082P05LogDown_exact : rdn (q11EdgeS002G021082P05LogArgument / pow2z q11EdgeS002G021082P05LogK) = q11EdgeS002G021082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G021082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P05LogArgument = N3.frac (14737679280312677579306856734897546882191529) (6326295425052111786808718322937689006250000) := rfl
  have hInt10 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12652590850104223573617436645875378012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14737679280312677579306856734897546882191529 : Int) * 1 * (12652590850104223573617436645875378012500000 : Int) = (14737679280312677579306856734897546882191529 : Int) * 6326295425052111786808718322937689006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P05LogArgument / pow2z q11EdgeS002G021082P05LogK) = N3.frac (14737679280312677579306856734897546882191529) (12652590850104223573617436645875378012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12652590850104223573617436645875378012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1280706056736 : Int) * 12652590850104223573617436645875378012500000 ≤ (14737679280312677579306856734897546882191529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6246087886219892633872863765409839788309504 rfl
  have hInt18 : (14737679280312677579306856734897546882191529 : Int) * 1099511627776 < ((1280706056736 : Int)+1) * 12652590850104223573617436645875378012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6406502963884330939744572880465538224190495 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082P05LogArgument / pow2z q11EdgeS002G021082P05LogK)) = N3.frac (1280706056736) 1099511627776 := root129_rdn_cert (1280706056736 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P05LogDown = N3.frac (40022064273) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280706056736 : Int) * 34359738368 = (40022064273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082P05LogArgument / pow2z q11EdgeS002G021082P05LogK)) = q11EdgeS002G021082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P05LogUp_exact : rup (q11EdgeS002G021082P05LogArgument / pow2z q11EdgeS002G021082P05LogK) = q11EdgeS002G021082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G021082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P05LogArgument = N3.frac (14737679280312677579306856734897546882191529) (6326295425052111786808718322937689006250000) := rfl
  have hInt10 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12652590850104223573617436645875378012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14737679280312677579306856734897546882191529 : Int) * 1 * (12652590850104223573617436645875378012500000 : Int) = (14737679280312677579306856734897546882191529 : Int) * 6326295425052111786808718322937689006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P05LogArgument / pow2z q11EdgeS002G021082P05LogK) = N3.frac (14737679280312677579306856734897546882191529) (12652590850104223573617436645875378012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12652590850104223573617436645875378012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1280706056737 : Int)-1) * 12652590850104223573617436645875378012500000 < (14737679280312677579306856734897546882191529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6246087886219892633872863765409839788309503 rfl
  have hInt18 : (14737679280312677579306856734897546882191529 : Int) * 1099511627776 ≤ (1280706056737 : Int) * 12652590850104223573617436645875378012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6406502963884330939744572880465538224190496 rfl
  have hBridge19 : (rup (q11EdgeS002G021082P05LogArgument / pow2z q11EdgeS002G021082P05LogK)) = N3.frac (1280706056737) 1099511627776 := root129_rup_cert (1280706056737 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P05LogUp = N3.frac (1280706056737) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280706056737 : Int) * 1099511627776 = (1280706056737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082P05LogArgument / pow2z q11EdgeS002G021082P05LogK)) = q11EdgeS002G021082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P05LogY_exact : logCoordinate q11EdgeS002G021082P05LogDown = q11EdgeS002G021082P05LogY := by
  have hBridge1 : q11EdgeS002G021082P05LogDown = N3.frac (40022064273) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((40022064273 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (5662325905 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082P05LogDown - (1 : Rat)) = N3.frac (5662325905) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((40022064273 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (74381802641 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082P05LogDown + (1 : Rat)) = N3.frac (74381802641) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5662325905 : Int) * 34359738368 * (74381802641 : Int) = (5662325905 : Int) * 34359738368 * (74381802641 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082P05LogDown - (1 : Rat)) / (q11EdgeS002G021082P05LogDown + (1 : Rat))) = N3.frac (5662325905) (74381802641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082P05LogDown = ((q11EdgeS002G021082P05LogDown - (1 : Rat)) / (q11EdgeS002G021082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082P05LogDown = N3.frac (5662325905) (74381802641) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt23 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5662325905 : Int) * 74381802641 = (5662325905 : Int) * 74381802641 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082P05LogDown = q11EdgeS002G021082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082P05LogH0 : Rat := ((3599492385738674004793756263796578113950571948342404077978976578999434969819716478441425140357460998643528380668 : Rat) / 3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893)
def q11EdgeS002G021082P05LogH1 : Rat := ((217199721411618473349878705938468259487304059787176496492916264514556013190446777508203591 : Rat) / 649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253)
def q11EdgeS002G021082P05LogH2 : Rat := ((117851606805364191154859335541256079191100881231546552258189494094688 : Rat) / 586818010347807352737093973536255175331463958354687074919736133049065)
def q11EdgeS002G021082P05LogH3 : Rat := ((3044137798061608998067478791427719798958040239 : Rat) / 21212899365953528061982802676297102346781763573)
def q11EdgeS002G021082P05LogH4 : Rat := ((61147735617261326944916 : Rat) / 547732603848342782913219)
def q11EdgeS002G021082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P05LogP1 : Rat := ((32061934654434069025 : Rat) / 5532652564124674574881)
def q11EdgeS002G021082P05LogP2 : Rat := ((1027967653785200285145939400618464450625 : Rat) / 30610244395315336308777493039389758076164161)
def q11EdgeS002G021082P05LogP3 : Rat := ((32958631742532996211861355363276154300096300719829954390625 : Rat) / 169355847142224344224269545032108275708936207317370007191843039841)
def q11EdgeS002G021082P05LogP4 : Rat := ((1056717497228649398129343664061243842483824500689113518323582526686883062890625 : Rat) / 936987061940933958981691928209897127176298209896056292566690421355485745927055420833921)
def q11EdgeS002G021082P05LogP5 : Rat := ((33880407344342071433221926443353369359825241848092742872963969930824092983204602910616697275390625 : Rat) / 5184023870799153548331211831736730003659858466677474191815506026180865656292405680197602850652039651179338401)
def q11EdgeS002G021082P05LogP6 : Rat := ((1086271406339903606297522932520289355265330831761779933423985842226946138884328029519939714245797613009267715087890625 : Rat) / 28681402961260457580469217600458192349829779446659606576849529830110464764423714101988260179121142023407349005282649709435513305281)
theorem q11EdgeS002G021082P05LogH6_exact : hsum (q11EdgeS002G021082P05LogY ^ 2) 6 0 = q11EdgeS002G021082P05LogH6 := by
  have hBridge1 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt2 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge6 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge8 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082P05LogH5_exact : hsum (q11EdgeS002G021082P05LogY ^ 2) 5 1 = q11EdgeS002G021082P05LogH5 := by
  have hBridge1 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt2 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge6 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge8 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32061934654434069025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5532652564124674574881 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH6)) = q11EdgeS002G021082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P05LogY ^ 2) 5 0 q11EdgeS002G021082P05LogH6 q11EdgeS002G021082P05LogH5 q11EdgeS002G021082P05LogH6_exact hBridge32
theorem q11EdgeS002G021082P05LogH4_exact : hsum (q11EdgeS002G021082P05LogY ^ 2) 4 2 = q11EdgeS002G021082P05LogH4 := by
  have hBridge1 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt2 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge6 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge8 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P05LogH4 = N3.frac (61147735617261326944916) (547732603848342782913219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60859178205371420323691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32061934654434069025 : Int) * (1 : Int) * (60859178205371420323691 : Int) = (32061934654434069025 : Int) * 5532652564124674574881 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH5) = N3.frac (32061934654434069025) (60859178205371420323691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60859178205371420323691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (547732603848342782913219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60859178205371420323691 + (32061934654434069025 : Int) * 9) * (547732603848342782913219 : Int) = (61147735617261326944916 : Int) * 9 * 60859178205371420323691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH5)) = N3.frac (61147735617261326944916) (547732603848342782913219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (547732603848342782913219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (547732603848342782913219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61147735617261326944916 : Int) * 547732603848342782913219 = (61147735617261326944916 : Int) * 547732603848342782913219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH5)) = q11EdgeS002G021082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P05LogY ^ 2) 4 1 q11EdgeS002G021082P05LogH5 q11EdgeS002G021082P05LogH4 q11EdgeS002G021082P05LogH5_exact hBridge32
theorem q11EdgeS002G021082P05LogH3_exact : hsum (q11EdgeS002G021082P05LogY ^ 2) 3 3 = q11EdgeS002G021082P05LogH3 := by
  have hBridge1 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt2 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge6 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge8 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P05LogH3 = N3.frac (3044137798061608998067478791427719798958040239) (21212899365953528061982802676297102346781763573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P05LogH4 = N3.frac (61147735617261326944916) (547732603848342782913219) := rfl
  have hInt19 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (547732603848342782913219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3030414195136218294568971810899586049540251939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32061934654434069025 : Int) * (61147735617261326944916 : Int) * (3030414195136218294568971810899586049540251939 : Int) = (1960514703627243356929568646876249916826900 : Int) * 5532652564124674574881 * 547732603848342782913219 := rfl
  have hBridge23 : ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH4) = N3.frac (1960514703627243356929568646876249916826900) (3030414195136218294568971810899586049540251939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3030414195136218294568971810899586049540251939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21212899365953528061982802676297102346781763573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3030414195136218294568971810899586049540251939 + (1960514703627243356929568646876249916826900 : Int) * 7) * (21212899365953528061982802676297102346781763573 : Int) = (3044137798061608998067478791427719798958040239 : Int) * 7 * 3030414195136218294568971810899586049540251939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH4)) = N3.frac (3044137798061608998067478791427719798958040239) (21212899365953528061982802676297102346781763573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21212899365953528061982802676297102346781763573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21212899365953528061982802676297102346781763573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3044137798061608998067478791427719798958040239 : Int) * 21212899365953528061982802676297102346781763573 = (3044137798061608998067478791427719798958040239 : Int) * 21212899365953528061982802676297102346781763573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH4)) = q11EdgeS002G021082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P05LogY ^ 2) 3 2 q11EdgeS002G021082P05LogH4 q11EdgeS002G021082P05LogH3 q11EdgeS002G021082P05LogH4_exact hBridge32
theorem q11EdgeS002G021082P05LogH2_exact : hsum (q11EdgeS002G021082P05LogY ^ 2) 2 4 = q11EdgeS002G021082P05LogH2 := by
  have hBridge1 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt2 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge6 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge8 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P05LogH2 = N3.frac (117851606805364191154859335541256079191100881231546552258189494094688) (586818010347807352737093973536255175331463958354687074919736133049065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P05LogH3 = N3.frac (3044137798061608998067478791427719798958040239) (21212899365953528061982802676297102346781763573) := rfl
  have hInt19 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21212899365953528061982802676297102346781763573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117363602069561470547418794707251035066292791670937414983947226609813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32061934654434069025 : Int) * (3044137798061608998067478791427719798958040239 : Int) * (117363602069561470547418794707251035066292791670937414983947226609813 : Int) = (97600947160544121488108166801008824961617912121827454848453496975 : Int) * 5532652564124674574881 * 21212899365953528061982802676297102346781763573 := rfl
  have hBridge23 : ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH3) = N3.frac (97600947160544121488108166801008824961617912121827454848453496975) (117363602069561470547418794707251035066292791670937414983947226609813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117363602069561470547418794707251035066292791670937414983947226609813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (586818010347807352737093973536255175331463958354687074919736133049065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117363602069561470547418794707251035066292791670937414983947226609813 + (97600947160544121488108166801008824961617912121827454848453496975 : Int) * 5) * (586818010347807352737093973536255175331463958354687074919736133049065 : Int) = (117851606805364191154859335541256079191100881231546552258189494094688 : Int) * 5 * 117363602069561470547418794707251035066292791670937414983947226609813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH3)) = N3.frac (117851606805364191154859335541256079191100881231546552258189494094688) (586818010347807352737093973536255175331463958354687074919736133049065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (586818010347807352737093973536255175331463958354687074919736133049065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (586818010347807352737093973536255175331463958354687074919736133049065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117851606805364191154859335541256079191100881231546552258189494094688 : Int) * 586818010347807352737093973536255175331463958354687074919736133049065 = (117851606805364191154859335541256079191100881231546552258189494094688 : Int) * 586818010347807352737093973536255175331463958354687074919736133049065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH3)) = q11EdgeS002G021082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P05LogY ^ 2) 2 3 q11EdgeS002G021082P05LogH3 q11EdgeS002G021082P05LogH2 q11EdgeS002G021082P05LogH3_exact hBridge32
theorem q11EdgeS002G021082P05LogH1_exact : hsum (q11EdgeS002G021082P05LogY ^ 2) 1 5 = q11EdgeS002G021082P05LogH1 := by
  have hBridge1 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt2 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge6 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge8 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P05LogH1 = N3.frac (217199721411618473349878705938468259487304059787176496492916264514556013190446777508203591) (649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P05LogH2 = N3.frac (117851606805364191154859335541256079191100881231546552258189494094688) (586818010347807352737093973536255175331463958354687074919736133049065) := rfl
  have hInt19 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (586818010347807352737093973536255175331463958354687074919736133049065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32061934654434069025 : Int) * (117851606805364191154859335541256079191100881231546552258189494094688 : Int) * (649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 : Int) = (755710103262728825107870521982023109579173301187492910010777181438805881296975295567840 : Int) * 5532652564124674574881 * 586818010347807352737093973536255175331463958354687074919736133049065 := rfl
  have hBridge23 : ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH2) = N3.frac (755710103262728825107870521982023109579173301187492910010777181438805881296975295567840) (649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 + (755710103262728825107870521982023109579173301187492910010777181438805881296975295567840 : Int) * 3) * (649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 : Int) = (217199721411618473349878705938468259487304059787176496492916264514556013190446777508203591 : Int) * 3 * 649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH2)) = N3.frac (217199721411618473349878705938468259487304059787176496492916264514556013190446777508203591) (649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217199721411618473349878705938468259487304059787176496492916264514556013190446777508203591 : Int) * 649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 = (217199721411618473349878705938468259487304059787176496492916264514556013190446777508203591 : Int) * 649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH2)) = q11EdgeS002G021082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P05LogY ^ 2) 1 4 q11EdgeS002G021082P05LogH2 q11EdgeS002G021082P05LogH1 q11EdgeS002G021082P05LogH2_exact hBridge32
theorem q11EdgeS002G021082P05LogH0_exact : hsum (q11EdgeS002G021082P05LogY ^ 2) 0 6 = q11EdgeS002G021082P05LogH0 := by
  have hBridge1 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt2 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge6 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge8 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P05LogH0 = N3.frac (3599492385738674004793756263796578113950571948342404077978976578999434969819716478441425140357460998643528380668) (3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P05LogH1 = N3.frac (217199721411618473349878705938468259487304059787176496492916264514556013190446777508203591) (649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253) := rfl
  have hInt19 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32061934654434069025 : Int) * (217199721411618473349878705938468259487304059787176496492916264514556013190446777508203591 : Int) * (3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 : Int) = (6963843274860595800226464403024221414290030934914463050830902856095070009079342064486364855597520376246868775 : Int) * 5532652564124674574881 * 649332033925067233574312506249458709133174659457967010748716461999351621927449406637907253 := rfl
  have hBridge23 : ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH1) = N3.frac (6963843274860595800226464403024221414290030934914463050830902856095070009079342064486364855597520376246868775) (3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 + (6963843274860595800226464403024221414290030934914463050830902856095070009079342064486364855597520376246868775 : Int) * 1) * (3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 : Int) = (3599492385738674004793756263796578113950571948342404077978976578999434969819716478441425140357460998643528380668 : Int) * 1 * 3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH1)) = N3.frac (3599492385738674004793756263796578113950571948342404077978976578999434969819716478441425140357460998643528380668) (3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3599492385738674004793756263796578113950571948342404077978976578999434969819716478441425140357460998643528380668 : Int) * 3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 = (3599492385738674004793756263796578113950571948342404077978976578999434969819716478441425140357460998643528380668 : Int) * 3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P05LogY ^ 2) * q11EdgeS002G021082P05LogH1)) = q11EdgeS002G021082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P05LogY ^ 2) 0 5 q11EdgeS002G021082P05LogH1 q11EdgeS002G021082P05LogH0 q11EdgeS002G021082P05LogH1_exact hBridge32
theorem q11EdgeS002G021082P05LogP0_exact : (q11EdgeS002G021082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P05LogP0 := by
  have hBridge1 : q11EdgeS002G021082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082P05LogP1_exact : (q11EdgeS002G021082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P05LogP1 := by
  have hBridge1 : q11EdgeS002G021082P05LogP1 = N3.frac (32061934654434069025) (5532652564124674574881) := rfl
  have hBridge2 : q11EdgeS002G021082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt4 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge8 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge10 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32061934654434069025 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 1 * 5532652564124674574881 := rfl
  have hBridge15 : (q11EdgeS002G021082P05LogP0 * (q11EdgeS002G021082P05LogY ^ 2)) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32061934654434069025 : Int) * 5532652564124674574881 = (32061934654434069025 : Int) * 5532652564124674574881 := rfl
  have hBridge19 : (q11EdgeS002G021082P05LogP0 * (q11EdgeS002G021082P05LogY ^ 2)) = q11EdgeS002G021082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P05LogY ^ 2) 0 q11EdgeS002G021082P05LogP0 q11EdgeS002G021082P05LogP1 q11EdgeS002G021082P05LogP0_exact hBridge19
theorem q11EdgeS002G021082P05LogP2_exact : (q11EdgeS002G021082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P05LogP2 := by
  have hBridge1 : q11EdgeS002G021082P05LogP2 = N3.frac (1027967653785200285145939400618464450625) (30610244395315336308777493039389758076164161) := rfl
  have hBridge2 : q11EdgeS002G021082P05LogP1 = N3.frac (32061934654434069025) (5532652564124674574881) := rfl
  have hBridge3 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt4 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge8 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge10 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge9.trans hBridge8
  have hInt11 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30610244395315336308777493039389758076164161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32061934654434069025 : Int) * (32061934654434069025 : Int) * (30610244395315336308777493039389758076164161 : Int) = (1027967653785200285145939400618464450625 : Int) * 5532652564124674574881 * 5532652564124674574881 := rfl
  have hBridge15 : (q11EdgeS002G021082P05LogP1 * (q11EdgeS002G021082P05LogY ^ 2)) = N3.frac (1027967653785200285145939400618464450625) (30610244395315336308777493039389758076164161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30610244395315336308777493039389758076164161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30610244395315336308777493039389758076164161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1027967653785200285145939400618464450625 : Int) * 30610244395315336308777493039389758076164161 = (1027967653785200285145939400618464450625 : Int) * 30610244395315336308777493039389758076164161 := rfl
  have hBridge19 : (q11EdgeS002G021082P05LogP1 * (q11EdgeS002G021082P05LogY ^ 2)) = q11EdgeS002G021082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P05LogY ^ 2) 1 q11EdgeS002G021082P05LogP1 q11EdgeS002G021082P05LogP2 q11EdgeS002G021082P05LogP1_exact hBridge19
theorem q11EdgeS002G021082P05LogP3_exact : (q11EdgeS002G021082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P05LogP3 := by
  have hBridge1 : q11EdgeS002G021082P05LogP3 = N3.frac (32958631742532996211861355363276154300096300719829954390625) (169355847142224344224269545032108275708936207317370007191843039841) := rfl
  have hBridge2 : q11EdgeS002G021082P05LogP2 = N3.frac (1027967653785200285145939400618464450625) (30610244395315336308777493039389758076164161) := rfl
  have hBridge3 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt4 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge8 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge10 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge9.trans hBridge8
  have hInt11 : (30610244395315336308777493039389758076164161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (169355847142224344224269545032108275708936207317370007191843039841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1027967653785200285145939400618464450625 : Int) * (32061934654434069025 : Int) * (169355847142224344224269545032108275708936207317370007191843039841 : Int) = (32958631742532996211861355363276154300096300719829954390625 : Int) * 30610244395315336308777493039389758076164161 * 5532652564124674574881 := rfl
  have hBridge15 : (q11EdgeS002G021082P05LogP2 * (q11EdgeS002G021082P05LogY ^ 2)) = N3.frac (32958631742532996211861355363276154300096300719829954390625) (169355847142224344224269545032108275708936207317370007191843039841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (169355847142224344224269545032108275708936207317370007191843039841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (169355847142224344224269545032108275708936207317370007191843039841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32958631742532996211861355363276154300096300719829954390625 : Int) * 169355847142224344224269545032108275708936207317370007191843039841 = (32958631742532996211861355363276154300096300719829954390625 : Int) * 169355847142224344224269545032108275708936207317370007191843039841 := rfl
  have hBridge19 : (q11EdgeS002G021082P05LogP2 * (q11EdgeS002G021082P05LogY ^ 2)) = q11EdgeS002G021082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P05LogY ^ 2) 2 q11EdgeS002G021082P05LogP2 q11EdgeS002G021082P05LogP3 q11EdgeS002G021082P05LogP2_exact hBridge19
theorem q11EdgeS002G021082P05LogP4_exact : (q11EdgeS002G021082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P05LogP4 := by
  have hBridge1 : q11EdgeS002G021082P05LogP4 = N3.frac (1056717497228649398129343664061243842483824500689113518323582526686883062890625) (936987061940933958981691928209897127176298209896056292566690421355485745927055420833921) := rfl
  have hBridge2 : q11EdgeS002G021082P05LogP3 = N3.frac (32958631742532996211861355363276154300096300719829954390625) (169355847142224344224269545032108275708936207317370007191843039841) := rfl
  have hBridge3 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt4 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge8 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge10 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge9.trans hBridge8
  have hInt11 : (169355847142224344224269545032108275708936207317370007191843039841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (936987061940933958981691928209897127176298209896056292566690421355485745927055420833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32958631742532996211861355363276154300096300719829954390625 : Int) * (32061934654434069025 : Int) * (936987061940933958981691928209897127176298209896056292566690421355485745927055420833921 : Int) = (1056717497228649398129343664061243842483824500689113518323582526686883062890625 : Int) * 169355847142224344224269545032108275708936207317370007191843039841 * 5532652564124674574881 := rfl
  have hBridge15 : (q11EdgeS002G021082P05LogP3 * (q11EdgeS002G021082P05LogY ^ 2)) = N3.frac (1056717497228649398129343664061243842483824500689113518323582526686883062890625) (936987061940933958981691928209897127176298209896056292566690421355485745927055420833921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (936987061940933958981691928209897127176298209896056292566690421355485745927055420833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (936987061940933958981691928209897127176298209896056292566690421355485745927055420833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1056717497228649398129343664061243842483824500689113518323582526686883062890625 : Int) * 936987061940933958981691928209897127176298209896056292566690421355485745927055420833921 = (1056717497228649398129343664061243842483824500689113518323582526686883062890625 : Int) * 936987061940933958981691928209897127176298209896056292566690421355485745927055420833921 := rfl
  have hBridge19 : (q11EdgeS002G021082P05LogP3 * (q11EdgeS002G021082P05LogY ^ 2)) = q11EdgeS002G021082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P05LogY ^ 2) 3 q11EdgeS002G021082P05LogP3 q11EdgeS002G021082P05LogP4 q11EdgeS002G021082P05LogP3_exact hBridge19
theorem q11EdgeS002G021082P05LogP5_exact : (q11EdgeS002G021082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P05LogP5 := by
  have hBridge1 : q11EdgeS002G021082P05LogP5 = N3.frac (33880407344342071433221926443353369359825241848092742872963969930824092983204602910616697275390625) (5184023870799153548331211831736730003659858466677474191815506026180865656292405680197602850652039651179338401) := rfl
  have hBridge2 : q11EdgeS002G021082P05LogP4 = N3.frac (1056717497228649398129343664061243842483824500689113518323582526686883062890625) (936987061940933958981691928209897127176298209896056292566690421355485745927055420833921) := rfl
  have hBridge3 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt4 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge8 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge10 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge9.trans hBridge8
  have hInt11 : (936987061940933958981691928209897127176298209896056292566690421355485745927055420833921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5184023870799153548331211831736730003659858466677474191815506026180865656292405680197602850652039651179338401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1056717497228649398129343664061243842483824500689113518323582526686883062890625 : Int) * (32061934654434069025 : Int) * (5184023870799153548331211831736730003659858466677474191815506026180865656292405680197602850652039651179338401 : Int) = (33880407344342071433221926443353369359825241848092742872963969930824092983204602910616697275390625 : Int) * 936987061940933958981691928209897127176298209896056292566690421355485745927055420833921 * 5532652564124674574881 := rfl
  have hBridge15 : (q11EdgeS002G021082P05LogP4 * (q11EdgeS002G021082P05LogY ^ 2)) = N3.frac (33880407344342071433221926443353369359825241848092742872963969930824092983204602910616697275390625) (5184023870799153548331211831736730003659858466677474191815506026180865656292405680197602850652039651179338401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5184023870799153548331211831736730003659858466677474191815506026180865656292405680197602850652039651179338401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5184023870799153548331211831736730003659858466677474191815506026180865656292405680197602850652039651179338401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33880407344342071433221926443353369359825241848092742872963969930824092983204602910616697275390625 : Int) * 5184023870799153548331211831736730003659858466677474191815506026180865656292405680197602850652039651179338401 = (33880407344342071433221926443353369359825241848092742872963969930824092983204602910616697275390625 : Int) * 5184023870799153548331211831736730003659858466677474191815506026180865656292405680197602850652039651179338401 := rfl
  have hBridge19 : (q11EdgeS002G021082P05LogP4 * (q11EdgeS002G021082P05LogY ^ 2)) = q11EdgeS002G021082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P05LogY ^ 2) 4 q11EdgeS002G021082P05LogP4 q11EdgeS002G021082P05LogP5 q11EdgeS002G021082P05LogP4_exact hBridge19
theorem q11EdgeS002G021082P05LogP6_exact : (q11EdgeS002G021082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P05LogP6 := by
  have hBridge1 : q11EdgeS002G021082P05LogP6 = N3.frac (1086271406339903606297522932520289355265330831761779933423985842226946138884328029519939714245797613009267715087890625) (28681402961260457580469217600458192349829779446659606576849529830110464764423714101988260179121142023407349005282649709435513305281) := rfl
  have hBridge2 : q11EdgeS002G021082P05LogP5 = N3.frac (33880407344342071433221926443353369359825241848092742872963969930824092983204602910616697275390625) (5184023870799153548331211831736730003659858466677474191815506026180865656292405680197602850652039651179338401) := rfl
  have hBridge3 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hInt4 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge8 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge10 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge9.trans hBridge8
  have hInt11 : (5184023870799153548331211831736730003659858466677474191815506026180865656292405680197602850652039651179338401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28681402961260457580469217600458192349829779446659606576849529830110464764423714101988260179121142023407349005282649709435513305281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33880407344342071433221926443353369359825241848092742872963969930824092983204602910616697275390625 : Int) * (32061934654434069025 : Int) * (28681402961260457580469217600458192349829779446659606576849529830110464764423714101988260179121142023407349005282649709435513305281 : Int) = (1086271406339903606297522932520289355265330831761779933423985842226946138884328029519939714245797613009267715087890625 : Int) * 5184023870799153548331211831736730003659858466677474191815506026180865656292405680197602850652039651179338401 * 5532652564124674574881 := rfl
  have hBridge15 : (q11EdgeS002G021082P05LogP5 * (q11EdgeS002G021082P05LogY ^ 2)) = N3.frac (1086271406339903606297522932520289355265330831761779933423985842226946138884328029519939714245797613009267715087890625) (28681402961260457580469217600458192349829779446659606576849529830110464764423714101988260179121142023407349005282649709435513305281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28681402961260457580469217600458192349829779446659606576849529830110464764423714101988260179121142023407349005282649709435513305281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28681402961260457580469217600458192349829779446659606576849529830110464764423714101988260179121142023407349005282649709435513305281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1086271406339903606297522932520289355265330831761779933423985842226946138884328029519939714245797613009267715087890625 : Int) * 28681402961260457580469217600458192349829779446659606576849529830110464764423714101988260179121142023407349005282649709435513305281 = (1086271406339903606297522932520289355265330831761779933423985842226946138884328029519939714245797613009267715087890625 : Int) * 28681402961260457580469217600458192349829779446659606576849529830110464764423714101988260179121142023407349005282649709435513305281 := rfl
  have hBridge19 : (q11EdgeS002G021082P05LogP5 * (q11EdgeS002G021082P05LogY ^ 2)) = q11EdgeS002G021082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P05LogY ^ 2) 5 q11EdgeS002G021082P05LogP5 q11EdgeS002G021082P05LogP6 q11EdgeS002G021082P05LogP5_exact hBridge19
def q11EdgeS002G021082P05LogPositive : QI := ⟨((929848854665 : Rat) / 1099511627776), ((929848854667 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G021082P05LogPositive_exact : logPos q11EdgeS002G021082P05LogArgument q11EdgeS002G021082P05LogK = q11EdgeS002G021082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082P05LogArgument q11EdgeS002G021082P05LogK q11EdgeS002G021082P05LogDown q11EdgeS002G021082P05LogUp q11EdgeS002G021082P05LogY q11EdgeS002G021082P05LogH0 q11EdgeS002G021082P05LogP6 q11EdgeS002G021082P05LogPositive
    q11EdgeS002G021082P05LogDown_exact q11EdgeS002G021082P05LogUp_exact q11EdgeS002G021082P05LogY_exact q11EdgeS002G021082P05LogH0_exact q11EdgeS002G021082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P05LogDown = N3.frac (40022064273) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G021082P05LogUp = N3.frac (1280706056737) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P05LogY = N3.frac (5662325905) (74381802641) := rfl
  have hBridge7 : q11EdgeS002G021082P05LogH0 = N3.frac (3599492385738674004793756263796578113950571948342404077978976578999434969819716478441425140357460998643528380668) (3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893) := rfl
  have hBridge8 : q11EdgeS002G021082P05LogP6 = N3.frac (1086271406339903606297522932520289355265330831761779933423985842226946138884328029519939714245797613009267715087890625) (28681402961260457580469217600458192349829779446659606576849529830110464764423714101988260179121142023407349005282649709435513305281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (40022064273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40022064272 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (74381802641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74381802640 rfl
  have hInt15 : (0 : Int) * 74381802641 ≤ (5662325905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5662325905 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G021082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5662325905 : Int) * (3599492385738674004793756263796578113950571948342404077978976578999434969819716478441425140357460998643528380668 : Int) * (267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413 : Int) = (20381498980618346377693780274751377904978365432665516420717999128656779609973073795634255597364312372646420610459117604540 : Int) * 74381802641 * 3592528542463813408993529799393553892536281917407489614928145676143339899810637136376938775501863478267281511893 := rfl
  have hBridge21 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogH0) = N3.frac (20381498980618346377693780274751377904978365432665516420717999128656779609973073795634255597364312372646420610459117604540) (267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (20381498980618346377693780274751377904978365432665516420717999128656779609973073795634255597364312372646420610459117604540 : Int) * (267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413 : Int) = (40762997961236692755387560549502755809956730865331032841435998257313559219946147591268511194728624745292841220918235209080 : Int) * 1 * 267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogH0)) = N3.frac (40762997961236692755387560549502755809956730865331032841435998257313559219946147591268511194728624745292841220918235209080) (267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (28681402961260457580469217600458192349829779446659606576849529830110464764423714101988260179121142023407349005282649709435513305281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2133374454531468324347813719732964854536654684745993043105927327376918849336149260434299314342348094815616836059941717108768346189940925047121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5662325905 : Int) * (1086271406339903606297522932520289355265330831761779933423985842226946138884328029519939714245797613009267715087890625 : Int) * (2133374454531468324347813719732964854536654684745993043105927327376918849336149260434299314342348094815616836059941717108768346189940925047121 : Int) = (6150822723979217425141385238141201354414630917079923305935810382794880011244458400068359358012277361529541588222322437744140625 : Int) * 74381802641 * 28681402961260457580469217600458192349829779446659606576849529830110464764423714101988260179121142023407349005282649709435513305281 := rfl
  have hBridge31 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogP6) = N3.frac (6150822723979217425141385238141201354414630917079923305935810382794880011244458400068359358012277361529541588222322437744140625) (2133374454531468324347813719732964854536654684745993043105927327376918849336149260434299314342348094815616836059941717108768346189940925047121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (74381802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5662325905 : Int) * (5662325905 : Int) * (5532652564124674574881 : Int) = (32061934654434069025 : Int) * 74381802641 * 74381802641 := rfl
  have hBridge36 : (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) = N3.frac (32061934654434069025) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G021082P05LogY ^ 2) = (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogY) := pow_two q11EdgeS002G021082P05LogY
  have hBridge38 : (q11EdgeS002G021082P05LogY ^ 2) = N3.frac (32061934654434069025) (5532652564124674574881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5532652564124674574881 - (32061934654434069025 : Int) * 1) * (5532652564124674574881 : Int) = (5500590629470240505856 : Int) * 1 * 5532652564124674574881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G021082P05LogY ^ 2)) = N3.frac (5500590629470240505856) (5532652564124674574881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2133374454531468324347813719732964854536654684745993043105927327376918849336149260434299314342348094815616836059941717108768346189940925047121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5532652564124674574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2121011467417809127798869873856732921230697945829795288033444493093395772950808459903746653013694007170705154284373236624723938605446092292096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5500590629470240505856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6150822723979217425141385238141201354414630917079923305935810382794880011244458400068359358012277361529541588222322437744140625 : Int) * 5532652564124674574881 * (2121011467417809127798869873856732921230697945829795288033444493093395772950808459903746653013694007170705154284373236624723938605446092292096 : Int) = (6150822723979217425141385238141201354414630917079923305935810382794880011244458400068359358012277361529541588222322437744140625 : Int) * 2133374454531468324347813719732964854536654684745993043105927327376918849336149260434299314342348094815616836059941717108768346189940925047121 * (5500590629470240505856 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogP6) / ((1 : Rat) - (q11EdgeS002G021082P05LogY ^ 2))) = N3.frac (6150822723979217425141385238141201354414630917079923305935810382794880011244458400068359358012277361529541588222322437744140625) (2121011467417809127798869873856732921230697945829795288033444493093395772950808459903746653013694007170705154284373236624723938605446092292096) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2121011467417809127798869873856732921230697945829795288033444493093395772950808459903746653013694007170705154284373236624723938605446092292096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1060505733708904563899434936928366460615348972914897644016722246546697886475404229951873326506847003585352577142186618312361969302723046146048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6150822723979217425141385238141201354414630917079923305935810382794880011244458400068359358012277361529541588222322437744140625 : Int) * (1060505733708904563899434936928366460615348972914897644016722246546697886475404229951873326506847003585352577142186618312361969302723046146048 : Int) = (6150822723979217425141385238141201354414630917079923305935810382794880011244458400068359358012277361529541588222322437744140625 : Int) * 1 * 2121011467417809127798869873856732921230697945829795288033444493093395772950808459903746653013694007170705154284373236624723938605446092292096 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogP6) / ((1 : Rat) - (q11EdgeS002G021082P05LogY ^ 2)))) = N3.frac (6150822723979217425141385238141201354414630917079923305935810382794880011244458400068359358012277361529541588222322437744140625) (1060505733708904563899434936928366460615348972914897644016722246546697886475404229951873326506847003585352577142186618312361969302723046146048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G021082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G021082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G021082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G021082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1280706056737 : Int) * 34359738368 - (40022064273 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS002G021082P05LogUp - q11EdgeS002G021082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1280706056736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (40022064273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1280706056736 : Int) = (1 : Int) * 1099511627776 * (40022064273 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G021082P05LogUp - q11EdgeS002G021082P05LogDown) / q11EdgeS002G021082P05LogDown) = N3.frac (1) (1280706056736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1060505733708904563899434936928366460615348972914897644016722246546697886475404229951873326506847003585352577142186618312361969302723046146048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((40762997961236692755387560549502755809956730865331032841435998257313559219946147591268511194728624745292841220918235209080 : Int) * 1060505733708904563899434936928366460615348972914897644016722246546697886475404229951873326506847003585352577142186618312361969302723046146048 - (6150822723979217425141385238141201354414630917079923305935810382794880011244458400068359358012277361529541588222322437744140625 : Int) * 267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413) * (244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088 : Int) = (37370094102447424193740101451175933366685206701596302945938055939998180064108206360113699881593318893146382780835731372037017857658975957577705 : Int) * 267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413 * 1060505733708904563899434936928366460615348972914897644016722246546697886475404229951873326506847003585352577142186618312361969302723046146048 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogP6) / ((1 : Rat) - (q11EdgeS002G021082P05LogY ^ 2))))) = N3.frac (37370094102447424193740101451175933366685206701596302945938055939998180064108206360113699881593318893146382780835731372037017857658975957577705) (244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G021082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (116814052813890912180313811507440878106186682101889303096705836750167470825108707961503380977192715562923643741533808150365645842041503744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((37370094102447424193740101451175933366685206701596302945938055939998180064108206360113699881593318893146382780835731372037017857658975957577705 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088) * (116814052813890912180313811507440878106186682101889303096705836750167470825108707961503380977192715562923643741533808150365645842041503744000000000000000000000 : Int) = (98788780831323422514063200703888250888557294250823593576463819050053811282412533545449553482273867075992712894052765036736017364198975666960672148635405285373 : Int) * 244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogP6) / ((1 : Rat) - (q11EdgeS002G021082P05LogY ^ 2))))) + ((q11EdgeS002G021082P05LogK : Rat) * L2.lo)) = N3.frac (98788780831323422514063200703888250888557294250823593576463819050053811282412533545449553482273867075992712894052765036736017364198975666960672148635405285373) (116814052813890912180313811507440878106186682101889303096705836750167470825108707961503380977192715562923643741533808150365645842041503744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1060505733708904563899434936928366460615348972914897644016722246546697886475404229951873326506847003585352577142186618312361969302723046146048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((40762997961236692755387560549502755809956730865331032841435998257313559219946147591268511194728624745292841220918235209080 : Int) * 1060505733708904563899434936928366460615348972914897644016722246546697886475404229951873326506847003585352577142186618312361969302723046146048 + (6150822723979217425141385238141201354414630917079923305935810382794880011244458400068359358012277361529541588222322437744140625 : Int) * 267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413) * (244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088 : Int) = (37370094102450265873838579849626348686665227936622042505421746864565522408505057594678894821374150475169784452976758020250776570625213750546455 : Int) * 267218749027702756872006147984443647122231044512540954912842419078991410454295524750454861783119814968202726065213220309413 * 1060505733708904563899434936928366460615348972914897644016722246546697886475404229951873326506847003585352577142186618312361969302723046146048 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogP6) / ((1 : Rat) - (q11EdgeS002G021082P05LogY ^ 2))))) = N3.frac (37370094102450265873838579849626348686665227936622042505421746864565522408505057594678894821374150475169784452976758020250776570625213750546455) (244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1280706056736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((37370094102450265873838579849626348686665227936622042505421746864565522408505057594678894821374150475169784452976758020250776570625213750546455 : Int) * 1280706056736 + (1 : Int) * 244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088) * (244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088 : Int) = (37370094102641548505163915706088732963915914900146200313877960808434067195229356686106580118294544173916901094666425018308799494707842389872663 : Int) * 244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088 * 1280706056736 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogP6) / ((1 : Rat) - (q11EdgeS002G021082P05LogY ^ 2))))) + ((q11EdgeS002G021082P05LogUp - q11EdgeS002G021082P05LogDown) / q11EdgeS002G021082P05LogDown)) = N3.frac (37370094102641548505163915706088732963915914900146200313877960808434067195229356686106580118294544173916901094666425018308799494707842389872663) (244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G021082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (116814052813890912180313811507440878106186682101889303096705836750167470825108707961503380977192715562923643741533808150365645842041503744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((37370094102641548505163915706088732963915914900146200313877960808434067195229356686106580118294544173916901094666425018308799494707842389872663 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088) * (116814052813890912180313811507440878106186682101889303096705836750167470825108707961503380977192715562923643741533808150365645842041503744000000000000000000000 : Int) = (98788780831415988199177484780292610969033806048242354839520598187273826086722861630845923153369259140034518663140449336252694306246434096833715978986724132867 : Int) * 244976824486756954260769470430452652402145612743341355767862838952287211775818377118882738423081657828216445319845108830155614908929023659737088 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogP6) / ((1 : Rat) - (q11EdgeS002G021082P05LogY ^ 2))))) + ((q11EdgeS002G021082P05LogUp - q11EdgeS002G021082P05LogDown) / q11EdgeS002G021082P05LogDown)) + ((q11EdgeS002G021082P05LogK : Rat) * L2.hi)) = N3.frac (98788780831415988199177484780292610969033806048242354839520598187273826086722861630845923153369259140034518663140449336252694306246434096833715978986724132867) (116814052813890912180313811507440878106186682101889303096705836750167470825108707961503380977192715562923643741533808150365645842041503744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (116814052813890912180313811507440878106186682101889303096705836750167470825108707961503380977192715562923643741533808150365645842041503744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (929848854665 : Int) * 116814052813890912180313811507440878106186682101889303096705836750167470825108707961503380977192715562923643741533808150365645842041503744000000000000000000000 ≤ (98788780831323422514063200703888250888557294250823593576463819050053811282412533545449553482273867075992712894052765036736017364198975666960672148635405285373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81637683636140467198162074639548370843032484796631169130495569850984176779557313819513697385330373340472716181941002932505000179034530961181882465941033320448 rfl
  have hInt114 : (98788780831323422514063200703888250888557294250823593576463819050053811282412533545449553482273867075992712894052765036736017364198975666960672148635405285373 : Int) * 1099511627776 < ((929848854665 : Int)+1) * 116814052813890912180313811507440878106186682101889303096705836750167470825108707961503380977192715562923643741533808150365645842041503744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35176369177750444982151736867892507263154197305258133966210266899183294045551394141989683591862342222450927559592805217860645663006972782818117534058966679551 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogP6) / ((1 : Rat) - (q11EdgeS002G021082P05LogY ^ 2))))) + ((q11EdgeS002G021082P05LogK : Rat) * L2.lo))) = N3.frac (929848854665) 1099511627776 := root129_rdn_cert (929848854665 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (116814052813890912180313811507440878106186682101889303096705836750167470825108707961503380977192715562923643741533808150365645842041503744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((929848854667 : Int)-1) * 116814052813890912180313811507440878106186682101889303096705836750167470825108707961503380977192715562923643741533808150365645842041503744000000000000000000000 < (98788780831415988199177484780292610969033806048242354839520598187273826086722861630845923153369259140034518663140449336252694306246434096833715978986724132867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66600677938456692454082968400471336851215554159834828710285078034883640177220557085142581715655956661576419076386989391066390810396594150554462422457271713791 rfl
  have hInt118 : (98788780831415988199177484780292610969033806048242354839520598187273826086722861630845923153369259140034518663140449336252694306246434096833715978986724132867 : Int) * 1099511627776 ≤ (929848854667 : Int) * 116814052813890912180313811507440878106186682101889303096705836750167470825108707961503380977192715562923643741533808150365645842041503744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50213374875434219726230843106969541254971127942054474386420758715283830647888150876360799261536758901347224665146818759299255031644909593445537577542728286208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogP6) / ((1 : Rat) - (q11EdgeS002G021082P05LogY ^ 2))))) + ((q11EdgeS002G021082P05LogUp - q11EdgeS002G021082P05LogDown) / q11EdgeS002G021082P05LogDown)) + ((q11EdgeS002G021082P05LogK : Rat) * L2.hi))) = N3.frac (929848854667) 1099511627776 := root129_rup_cert (929848854667 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G021082P05LogPositive.lo = N3.frac (929848854665) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G021082P05LogPositive.hi = N3.frac (929848854667) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (929848854665 : Int) * 1099511627776 = (929848854665 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogP6) / ((1 : Rat) - (q11EdgeS002G021082P05LogY ^ 2))))) + ((q11EdgeS002G021082P05LogK : Rat) * L2.lo))) = q11EdgeS002G021082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (929848854667 : Int) * 1099511627776 = (929848854667 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082P05LogY * q11EdgeS002G021082P05LogP6) / ((1 : Rat) - (q11EdgeS002G021082P05LogY ^ 2))))) + ((q11EdgeS002G021082P05LogUp - q11EdgeS002G021082P05LogDown) / q11EdgeS002G021082P05LogDown)) + ((q11EdgeS002G021082P05LogK : Rat) * L2.hi))) = q11EdgeS002G021082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G021082P05LogValue : QI := ⟨((929848854665 : Rat) / 1099511627776), ((929848854667 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G021082P05LogValue_exact : logI q11EdgeS002G021082P05LogArgument = q11EdgeS002G021082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082P05LogArgument q11EdgeS002G021082P05LogK q11EdgeS002G021082P05LogPositive q11EdgeS002G021082P05LogValue q11EdgeS002G021082P05LogK_exact q11EdgeS002G021082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P05LogArgument = N3.frac (14737679280312677579306856734897546882191529) (6326295425052111786808718322937689006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6326295425052111786808718322937689006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6326295425052111786808718322937689006249999 rfl
  have hInt7 : (0 : Int) * 6326295425052111786808718322937689006250000 < (14737679280312677579306856734897546882191529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14737679280312677579306856734897546882191528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P05LogPositive.lo = N3.frac (929848854665) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G021082P05LogPositive.hi = N3.frac (929848854667) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G021082P05LogValue.lo = N3.frac (929848854665) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G021082P05LogValue.hi = N3.frac (929848854667) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (929848854665 : Int) * 1099511627776 = (929848854665 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G021082P05LogPositive.lo = q11EdgeS002G021082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (929848854667 : Int) * 1099511627776 = (929848854667 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G021082P05LogPositive.hi = q11EdgeS002G021082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082P05AtanMagnitude : Rat := ((3812903838302425589773 : Rat) / 446591088325000000000)
def q11EdgeS002G021082P05AtanReduced : Rat := ((446591088325000000000 : Rat) / 3812903838302425589773)
def q11EdgeS002G021082P05AtanRatio : Rat := ((446591088325000000000 : Rat) / 3812903838302425589773)
def q11EdgeS002G021082P05AtanDown : Rat := ((16097707787 : Rat) / 137438953472)
def q11EdgeS002G021082P05AtanUp : Rat := ((128781662297 : Rat) / 1099511627776)
def q11EdgeS002G021082P05AtanIndex : Nat := 0
theorem q11EdgeS002G021082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082P05AtanArgument = q11EdgeS002G021082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082P05AtanArgument = N3.frac (3812903838302425589773) (446591088325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (446591088325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446591088324999999999 rfl
  have hInt5 : (0 : Int) * 446591088325000000000 ≤ (3812903838302425589773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3812903838302425589773 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082P05AtanMagnitude = N3.frac (3812903838302425589773) (446591088325000000000) := rfl
  have hInt8 : (446591088325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (446591088325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3812903838302425589773 : Int) * 446591088325000000000 = (3812903838302425589773 : Int) * 446591088325000000000 := rfl
  have hBridge11 : q11EdgeS002G021082P05AtanArgument = q11EdgeS002G021082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082P05AtanMagnitude = q11EdgeS002G021082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G021082P05AtanMagnitude = N3.frac (3812903838302425589773) (446591088325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (446591088325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446591088324999999999 rfl
  have hInt5 : (1 : Int) * 446591088325000000000 < (3812903838302425589773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3366312749977425589772 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (446591088325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3812903838302425589773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3812903838302425589773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 446591088325000000000 * (3812903838302425589773 : Int) = (446591088325000000000 : Int) * 1 * (3812903838302425589773 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082P05AtanMagnitude) = N3.frac (446591088325000000000) (3812903838302425589773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082P05AtanReduced = N3.frac (446591088325000000000) (3812903838302425589773) := rfl
  have hInt14 : (3812903838302425589773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3812903838302425589773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (446591088325000000000 : Int) * 3812903838302425589773 = (446591088325000000000 : Int) * 3812903838302425589773 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082P05AtanMagnitude) = q11EdgeS002G021082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082P05AtanIndex_exact : atIdx q11EdgeS002G021082P05AtanReduced = q11EdgeS002G021082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G021082P05AtanReduced = N3.frac (446591088325000000000) (3812903838302425589773) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3812903838302425589773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3812903838302425589772 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (446591088325000000000 : Int) * 8 < (1 : Int) * 3812903838302425589773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240175131702425589772 rfl
  have hBridge13 : q11EdgeS002G021082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G021082P05AtanIndex]
theorem q11EdgeS002G021082P05AtanRatio_exact : (q11EdgeS002G021082P05AtanReduced - (q11EdgeS002G021082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082P05AtanReduced * ((q11EdgeS002G021082P05AtanIndex : Rat) / 4)) = q11EdgeS002G021082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G021082P05AtanReduced = N3.frac (446591088325000000000) (3812903838302425589773) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G021082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G021082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3812903838302425589773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3812903838302425589773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((446591088325000000000 : Int) * 1 - (0 : Int) * 3812903838302425589773) * (3812903838302425589773 : Int) = (446591088325000000000 : Int) * 3812903838302425589773 * 1 := rfl
  have hBridge16 : (q11EdgeS002G021082P05AtanReduced - ((q11EdgeS002G021082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (446591088325000000000) (3812903838302425589773) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3812903838302425589773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (446591088325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3812903838302425589773 * 1 := rfl
  have hBridge22 : (q11EdgeS002G021082P05AtanReduced * ((q11EdgeS002G021082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082P05AtanReduced * ((q11EdgeS002G021082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3812903838302425589773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3812903838302425589773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (446591088325000000000 : Int) * 1 * (3812903838302425589773 : Int) = (446591088325000000000 : Int) * 3812903838302425589773 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P05AtanReduced - ((q11EdgeS002G021082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P05AtanReduced * ((q11EdgeS002G021082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (446591088325000000000) (3812903838302425589773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082P05AtanRatio = N3.frac (446591088325000000000) (3812903838302425589773) := rfl
  have hInt35 : (3812903838302425589773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3812903838302425589773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (446591088325000000000 : Int) * 3812903838302425589773 = (446591088325000000000 : Int) * 3812903838302425589773 := rfl
  have hBridge38 : ((q11EdgeS002G021082P05AtanReduced - ((q11EdgeS002G021082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P05AtanReduced * ((q11EdgeS002G021082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082P05AtanDown_exact : rdn q11EdgeS002G021082P05AtanRatio = q11EdgeS002G021082P05AtanDown := by
  have hBridge1 : q11EdgeS002G021082P05AtanRatio = N3.frac (446591088325000000000) (3812903838302425589773) := rfl
  have hInt2 : 0 < (3812903838302425589773 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (128781662296 : Int) * 3812903838302425589773 ≤ (446591088325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3090977095384882701192 rfl
  have hInt4 : (446591088325000000000 : Int) * 1099511627776 < ((128781662296 : Int)+1) * 3812903838302425589773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 721926742917542888580 rfl
  have hBridge5 : (rdn q11EdgeS002G021082P05AtanRatio) = N3.frac (128781662296) 1099511627776 := root129_rdn_cert (128781662296 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128781662296 : Int) * 137438953472 = (16097707787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082P05AtanRatio) = q11EdgeS002G021082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082P05AtanUp_exact : rup q11EdgeS002G021082P05AtanRatio = q11EdgeS002G021082P05AtanUp := by
  have hBridge1 : q11EdgeS002G021082P05AtanRatio = N3.frac (446591088325000000000) (3812903838302425589773) := rfl
  have hInt2 : 0 < (3812903838302425589773 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((128781662297 : Int)-1) * 3812903838302425589773 < (446591088325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3090977095384882701191 rfl
  have hInt4 : (446591088325000000000 : Int) * 1099511627776 ≤ (128781662297 : Int) * 3812903838302425589773 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721926742917542888581 rfl
  have hBridge5 : (rup q11EdgeS002G021082P05AtanRatio) = N3.frac (128781662297) 1099511627776 := root129_rup_cert (128781662297 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P05AtanUp = N3.frac (128781662297) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128781662297 : Int) * 1099511627776 = (128781662297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082P05AtanRatio) = q11EdgeS002G021082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082P05AtanH0 : Rat := ((1185029980550107890555578519611711395153656065246373599436436739916806643389981103459691953469638349313869498994651 : Rat) / (495 * 2 ^ 370))
def q11EdgeS002G021082P05AtanH1 : Rat := ((20835699102349756389257058983432464396934499124054017606289303798459950301679957970337404941 : Rat) / (495 * 2 ^ 296))
def q11EdgeS002G021082P05AtanH2 : Rat := ((660789215268530558178525082389356978461818288408351850879033574701771 : Rat) / (495 * 2 ^ 222))
def q11EdgeS002G021082P05AtanH3 : Rat := ((34951700228629047103414309478570939627032641295 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G021082P05AtanH4 : Rat := ((205451899482303625466303 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G021082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P05AtanP1 : Rat := ((259136195995640437369 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G021082P05AtanP2 : Rat := ((67151568075090975047176822434333611642161 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G021082P05AtanP3 : Rat := ((17401401906121366160863103088259646378756871494853568360314409 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G021082P05AtanP4 : Rat := ((4509333094943577439772249732981890303965953438859084352714400586807533359112749921 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G021082P05AtanP5 : Rat := ((1168531424700926772322552306907057037172313310490150497497196035066501454609769355605566668128760197849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G021082P05AtanP6 : Rat := ((302808788298364315521948939115234442052129018751142500372694140790960959114285009907573929633054377044843920749097333019281 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G021082P05AtanH6_exact : hsum (-q11EdgeS002G021082P05AtanDown ^ 2) 6 0 = q11EdgeS002G021082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge8 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (-259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082P05AtanH5_exact : hsum (-q11EdgeS002G021082P05AtanDown ^ 2) 5 1 = q11EdgeS002G021082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge8 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (-259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-259136195995640437369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH6)) = q11EdgeS002G021082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P05AtanDown ^ 2) 5 0 q11EdgeS002G021082P05AtanH6 q11EdgeS002G021082P05AtanH5 q11EdgeS002G021082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_64c9d93532c7352a : q11EdgeS002G021082P05AtanH4 = N3.frac (205451899482303625466303) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanH4_exact : hsum (-q11EdgeS002G021082P05AtanDown ^ 2) 4 2 = q11EdgeS002G021082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge8 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (-259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P05AtanH4 = N3.frac (205451899482303625466303) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_64c9d93532c7352a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-259136195995640437369 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-259136195995640437369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH5) = N3.frac (-259136195995640437369) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-259136195995640437369 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205451899482303625466303 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH5)) = N3.frac (205451899482303625466303) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205451899482303625466303 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205451899482303625466303 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH5)) = q11EdgeS002G021082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P05AtanDown ^ 2) 4 1 q11EdgeS002G021082P05AtanH5 q11EdgeS002G021082P05AtanH4 q11EdgeS002G021082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b77a7f17937905b8 : q11EdgeS002G021082P05AtanH3 = N3.frac (34951700228629047103414309478570939627032641295) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanH3_exact : hsum (-q11EdgeS002G021082P05AtanDown ^ 2) 3 3 = q11EdgeS002G021082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge8 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (-259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P05AtanH3 = N3.frac (34951700228629047103414309478570939627032641295) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b77a7f17937905b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P05AtanH4 = N3.frac (205451899482303625466303) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_64c9d93532c7352a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-259136195995640437369 : Int) * (205451899482303625466303 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-53240023691922850396895466472009285491476807 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH4) = N3.frac (-53240023691922850396895466472009285491476807) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-53240023691922850396895466472009285491476807 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (34951700228629047103414309478570939627032641295 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH4)) = N3.frac (34951700228629047103414309478570939627032641295) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (34951700228629047103414309478570939627032641295 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (34951700228629047103414309478570939627032641295 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH4)) = q11EdgeS002G021082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P05AtanDown ^ 2) 3 2 q11EdgeS002G021082P05AtanH4 q11EdgeS002G021082P05AtanH3 q11EdgeS002G021082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c880de2546dd5546 : q11EdgeS002G021082P05AtanH2 = N3.frac (660789215268530558178525082389356978461818288408351850879033574701771) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanH2_exact : hsum (-q11EdgeS002G021082P05AtanDown ^ 2) 2 4 = q11EdgeS002G021082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge8 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (-259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P05AtanH2 = N3.frac (660789215268530558178525082389356978461818288408351850879033574701771) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c880de2546dd5546
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P05AtanH3 = N3.frac (34951700228629047103414309478570939627032641295) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b77a7f17937905b8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-259136195995640437369 : Int) * (34951700228629047103414309478570939627032641295 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-1293892948689555347896708202875776142140207209905463605656155793265 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH3) = N3.frac (-1293892948689555347896708202875776142140207209905463605656155793265) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-1293892948689555347896708202875776142140207209905463605656155793265 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (660789215268530558178525082389356978461818288408351850879033574701771 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH3)) = N3.frac (660789215268530558178525082389356978461818288408351850879033574701771) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (660789215268530558178525082389356978461818288408351850879033574701771 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (660789215268530558178525082389356978461818288408351850879033574701771 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH3)) = q11EdgeS002G021082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P05AtanDown ^ 2) 2 3 q11EdgeS002G021082P05AtanH3 q11EdgeS002G021082P05AtanH2 q11EdgeS002G021082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e13a3274c9ec3d0e : q11EdgeS002G021082P05AtanH1 = N3.frac (20835699102349756389257058983432464396934499124054017606289303798459950301679957970337404941) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanH1_exact : hsum (-q11EdgeS002G021082P05AtanDown ^ 2) 1 5 = q11EdgeS002G021082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge8 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (-259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P05AtanH1 = N3.frac (20835699102349756389257058983432464396934499124054017606289303798459950301679957970337404941) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e13a3274c9ec3d0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P05AtanH2 = N3.frac (660789215268530558178525082389356978461818288408351850879033574701771) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c880de2546dd5546
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-259136195995640437369 : Int) * (660789215268530558178525082389356978461818288408351850879033574701771 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-171234403599631375386287178289247888908768685625949978395894585507106852129451812178880499 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH2) = N3.frac (-171234403599631375386287178289247888908768685625949978395894585507106852129451812178880499) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-171234403599631375386287178289247888908768685625949978395894585507106852129451812178880499 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20835699102349756389257058983432464396934499124054017606289303798459950301679957970337404941 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH2)) = N3.frac (20835699102349756389257058983432464396934499124054017606289303798459950301679957970337404941) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20835699102349756389257058983432464396934499124054017606289303798459950301679957970337404941 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20835699102349756389257058983432464396934499124054017606289303798459950301679957970337404941 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH2)) = q11EdgeS002G021082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P05AtanDown ^ 2) 1 4 q11EdgeS002G021082P05AtanH2 q11EdgeS002G021082P05AtanH1 q11EdgeS002G021082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_81c4a454ebb7a3bd : q11EdgeS002G021082P05AtanH0 = N3.frac (1185029980550107890555578519611711395153656065246373599436436739916806643389981103459691953469638349313869498994651) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanH0_exact : hsum (-q11EdgeS002G021082P05AtanDown ^ 2) 0 6 = q11EdgeS002G021082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge8 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (-259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P05AtanH0 = N3.frac (1185029980550107890555578519611711395153656065246373599436436739916806643389981103459691953469638349313869498994651) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_81c4a454ebb7a3bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P05AtanH1 = N3.frac (20835699102349756389257058983432464396934499124054017606289303798459950301679957970337404941) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e13a3274c9ec3d0e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-259136195995640437369 : Int) * (20835699102349756389257058983432464396934499124054017606289303798459950301679957970337404941 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-5399283806292695997041405288867757282529905144275576627674907733439467260111624363187794831633210878957701640229 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH1) = N3.frac (-5399283806292695997041405288867757282529905144275576627674907733439467260111624363187794831633210878957701640229) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-5399283806292695997041405288867757282529905144275576627674907733439467260111624363187794831633210878957701640229 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1185029980550107890555578519611711395153656065246373599436436739916806643389981103459691953469638349313869498994651 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH1)) = N3.frac (1185029980550107890555578519611711395153656065246373599436436739916806643389981103459691953469638349313869498994651) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1185029980550107890555578519611711395153656065246373599436436739916806643389981103459691953469638349313869498994651 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1185029980550107890555578519611711395153656065246373599436436739916806643389981103459691953469638349313869498994651 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P05AtanDown ^ 2)) * q11EdgeS002G021082P05AtanH1)) = q11EdgeS002G021082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P05AtanDown ^ 2) 0 5 q11EdgeS002G021082P05AtanH1 q11EdgeS002G021082P05AtanH0 q11EdgeS002G021082P05AtanH1_exact hBridge33
theorem q11EdgeS002G021082P05AtanP0_exact : (q11EdgeS002G021082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G021082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0e066d1c944273a3 : q11EdgeS002G021082P05AtanP1 = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanP1_exact : (q11EdgeS002G021082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G021082P05AtanP1 = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0e066d1c944273a3
  have hBridge2 : q11EdgeS002G021082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge10 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (259136195995640437369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P05AtanP0 * (q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259136195995640437369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (259136195995640437369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P05AtanP0 * (q11EdgeS002G021082P05AtanDown ^ 2)) = q11EdgeS002G021082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P05AtanDown ^ 2) 0 q11EdgeS002G021082P05AtanP0 q11EdgeS002G021082P05AtanP1 q11EdgeS002G021082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_36b9d1fb04d53642 : q11EdgeS002G021082P05AtanP2 = N3.frac (67151568075090975047176822434333611642161) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanP2_exact : (q11EdgeS002G021082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G021082P05AtanP2 = N3.frac (67151568075090975047176822434333611642161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_36b9d1fb04d53642
  have hBridge2 : q11EdgeS002G021082P05AtanP1 = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0e066d1c944273a3
  have hBridge3 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge10 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259136195995640437369 : Int) * (259136195995640437369 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (67151568075090975047176822434333611642161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P05AtanP1 * (q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (67151568075090975047176822434333611642161) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67151568075090975047176822434333611642161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (67151568075090975047176822434333611642161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P05AtanP1 * (q11EdgeS002G021082P05AtanDown ^ 2)) = q11EdgeS002G021082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P05AtanDown ^ 2) 1 q11EdgeS002G021082P05AtanP1 q11EdgeS002G021082P05AtanP2 q11EdgeS002G021082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_579b97d5010e18ba : q11EdgeS002G021082P05AtanP3 = N3.frac (17401401906121366160863103088259646378756871494853568360314409) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanP3_exact : (q11EdgeS002G021082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G021082P05AtanP3 = N3.frac (17401401906121366160863103088259646378756871494853568360314409) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_579b97d5010e18ba
  have hBridge2 : q11EdgeS002G021082P05AtanP2 = N3.frac (67151568075090975047176822434333611642161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_36b9d1fb04d53642
  have hBridge3 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge10 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67151568075090975047176822434333611642161 : Int) * (259136195995640437369 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (17401401906121366160863103088259646378756871494853568360314409 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P05AtanP2 * (q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (17401401906121366160863103088259646378756871494853568360314409) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17401401906121366160863103088259646378756871494853568360314409 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (17401401906121366160863103088259646378756871494853568360314409 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P05AtanP2 * (q11EdgeS002G021082P05AtanDown ^ 2)) = q11EdgeS002G021082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P05AtanDown ^ 2) 2 q11EdgeS002G021082P05AtanP2 q11EdgeS002G021082P05AtanP3 q11EdgeS002G021082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6ce5bddffd2942b4 : q11EdgeS002G021082P05AtanP4 = N3.frac (4509333094943577439772249732981890303965953438859084352714400586807533359112749921) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanP4_exact : (q11EdgeS002G021082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G021082P05AtanP4 = N3.frac (4509333094943577439772249732981890303965953438859084352714400586807533359112749921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6ce5bddffd2942b4
  have hBridge2 : q11EdgeS002G021082P05AtanP3 = N3.frac (17401401906121366160863103088259646378756871494853568360314409) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_579b97d5010e18ba
  have hBridge3 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge10 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17401401906121366160863103088259646378756871494853568360314409 : Int) * (259136195995640437369 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (4509333094943577439772249732981890303965953438859084352714400586807533359112749921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P05AtanP3 * (q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (4509333094943577439772249732981890303965953438859084352714400586807533359112749921) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4509333094943577439772249732981890303965953438859084352714400586807533359112749921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (4509333094943577439772249732981890303965953438859084352714400586807533359112749921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P05AtanP3 * (q11EdgeS002G021082P05AtanDown ^ 2)) = q11EdgeS002G021082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P05AtanDown ^ 2) 3 q11EdgeS002G021082P05AtanP3 q11EdgeS002G021082P05AtanP4 q11EdgeS002G021082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a36570dfe1750a88 : q11EdgeS002G021082P05AtanP5 = N3.frac (1168531424700926772322552306907057037172313310490150497497196035066501454609769355605566668128760197849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanP5_exact : (q11EdgeS002G021082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G021082P05AtanP5 = N3.frac (1168531424700926772322552306907057037172313310490150497497196035066501454609769355605566668128760197849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a36570dfe1750a88
  have hBridge2 : q11EdgeS002G021082P05AtanP4 = N3.frac (4509333094943577439772249732981890303965953438859084352714400586807533359112749921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6ce5bddffd2942b4
  have hBridge3 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge10 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4509333094943577439772249732981890303965953438859084352714400586807533359112749921 : Int) * (259136195995640437369 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1168531424700926772322552306907057037172313310490150497497196035066501454609769355605566668128760197849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P05AtanP4 * (q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (1168531424700926772322552306907057037172313310490150497497196035066501454609769355605566668128760197849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1168531424700926772322552306907057037172313310490150497497196035066501454609769355605566668128760197849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1168531424700926772322552306907057037172313310490150497497196035066501454609769355605566668128760197849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P05AtanP4 * (q11EdgeS002G021082P05AtanDown ^ 2)) = q11EdgeS002G021082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P05AtanDown ^ 2) 4 q11EdgeS002G021082P05AtanP4 q11EdgeS002G021082P05AtanP5 q11EdgeS002G021082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8797e604e02a16f4 : q11EdgeS002G021082P05AtanP6 = N3.frac (302808788298364315521948939115234442052129018751142500372694140790960959114285009907573929633054377044843920749097333019281) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanP6_exact : (q11EdgeS002G021082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G021082P05AtanP6 = N3.frac (302808788298364315521948939115234442052129018751142500372694140790960959114285009907573929633054377044843920749097333019281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8797e604e02a16f4
  have hBridge2 : q11EdgeS002G021082P05AtanP5 = N3.frac (1168531424700926772322552306907057037172313310490150497497196035066501454609769355605566668128760197849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a36570dfe1750a88
  have hBridge3 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16097707787 : Int) * (16097707787 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (259136195995640437369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P05AtanDown ^ 2) = (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanDown) := pow_two q11EdgeS002G021082P05AtanDown
  have hBridge10 : (q11EdgeS002G021082P05AtanDown ^ 2) = N3.frac (259136195995640437369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1168531424700926772322552306907057037172313310490150497497196035066501454609769355605566668128760197849 : Int) * (259136195995640437369 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (302808788298364315521948939115234442052129018751142500372694140790960959114285009907573929633054377044843920749097333019281 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P05AtanP5 * (q11EdgeS002G021082P05AtanDown ^ 2)) = N3.frac (302808788298364315521948939115234442052129018751142500372694140790960959114285009907573929633054377044843920749097333019281) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302808788298364315521948939115234442052129018751142500372694140790960959114285009907573929633054377044843920749097333019281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (302808788298364315521948939115234442052129018751142500372694140790960959114285009907573929633054377044843920749097333019281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P05AtanP5 * (q11EdgeS002G021082P05AtanDown ^ 2)) = q11EdgeS002G021082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P05AtanDown ^ 2) 5 q11EdgeS002G021082P05AtanP5 q11EdgeS002G021082P05AtanP6 q11EdgeS002G021082P05AtanP5_exact hBridge19
def q11EdgeS002G021082P05AtanSeries : QI := ⟨((4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939 : Rat) / (6435 * 2 ^ 481)), ((4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS002G021082P05AtanShifted : QI := ⟨((4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939 : Rat) / (6435 * 2 ^ 481)), ((4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS002G021082P05AtanPositive : QI := ⟨((1114374288478271003115501372345025130494364137353632420975452782371624915326073969519385702480760184761022896998529123989385607366223543884298982886489403907216127 : Rat) / (122737884521484375 * 2 ^ 481)), ((1114374288479060005791412482866981804452094830523783297394678079885846790148248295426481528040122181131399833112613397924272154774961178638241059948809392180063489 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS002G021082P05AtanValue : QI := ⟨((799455631525 : Rat) / 549755813888), ((399727815763 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9cecdd10eaace45a : q11EdgeS002G021082P05AtanSeries.lo = N3.frac (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba6c2309d764959e : q11EdgeS002G021082P05AtanSeries.hi = N3.frac (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanSeries_exact : atser q11EdgeS002G021082P05AtanRatio = q11EdgeS002G021082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082P05AtanRatio q11EdgeS002G021082P05AtanDown q11EdgeS002G021082P05AtanUp q11EdgeS002G021082P05AtanH0 q11EdgeS002G021082P05AtanP6 q11EdgeS002G021082P05AtanSeries
    q11EdgeS002G021082P05AtanDown_exact q11EdgeS002G021082P05AtanUp_exact q11EdgeS002G021082P05AtanH0_exact q11EdgeS002G021082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P05AtanDown = N3.frac (16097707787) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G021082P05AtanUp = N3.frac (128781662297) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P05AtanH0 = N3.frac (1185029980550107890555578519611711395153656065246373599436436739916806643389981103459691953469638349313869498994651) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_81c4a454ebb7a3bd
  have hBridge7 : q11EdgeS002G021082P05AtanP6 = N3.frac (302808788298364315521948939115234442052129018751142500372694140790960959114285009907573929633054377044843920749097333019281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8797e604e02a16f4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (16097707787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16097707787 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G021082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (16097707787 : Int) * (1185029980550107890555578519611711395153656065246373599436436739916806643389981103459691953469638349313869498994651 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (19076266345729930333486680091443378742161643303036328365159146519691672035472230886945935799989438923823703141067982074047337 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanH0) = N3.frac (19076266345729930333486680091443378742161643303036328365159146519691672035472230886945935799989438923823703141067982074047337) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16097707787 : Int) * (302808788298364315521948939115234442052129018751142500372694140790960959114285009907573929633054377044843920749097333019281 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (4874527389362613721340602406611698368153157565078935643396168872379926570747014426926524997332209497949218031242355010965411974841147 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanP6) = N3.frac (4874527389362613721340602406611698368153157565078935643396168872379926570747014426926524997332209497949218031242355010965411974841147) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4874527389362613721340602406611698368153157565078935643396168872379926570747014426926524997332209497949218031242355010965411974841147 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (4874527389362613721340602406611698368153157565078935643396168872379926570747014426926524997332209497949218031242355010965411974841147 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanP6) / (13 : Rat)) = N3.frac (4874527389362613721340602406611698368153157565078935643396168872379926570747014426926524997332209497949218031242355010965411974841147) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((19076266345729930333486680091443378742161643303036328365159146519691672035472230886945935799989438923823703141067982074047337 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (4874527389362613721340602406611698368153157565078935643396168872379926570747014426926524997332209497949218031242355010965411974841147 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanH0) - ((q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanP6) / (13 : Rat))) = N3.frac (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((19076266345729930333486680091443378742161643303036328365159146519691672035472230886945935799989438923823703141067982074047337 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (4874527389362613721340602406611698368153157565078935643396168872379926570747014426926524997332209497949218031242355010965411974841147 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (4684426282089612879855682817833434005928105976047953310505996262872106882724712946695637304818517108612128848234851625222375103529982918338752200469 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanH0) + ((q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanP6) / (13 : Rat))) = N3.frac (4684426282089612879855682817833434005928105976047953310505996262872106882724712946695637304818517108612128848234851625222375103529982918338752200469) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((128781662297 : Int) * 137438953472 - (16097707787 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G021082P05AtanUp - q11EdgeS002G021082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((4684426282089612879855682817833434005928105976047953310505996262872106882724712946695637304818517108612128848234851625222375103529982918338752200469 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanH0) + ((q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P05AtanUp - q11EdgeS002G021082P05AtanDown)) = N3.frac (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G021082P05AtanSeries.lo = N3.frac (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9cecdd10eaace45a
  have hBridge52 : q11EdgeS002G021082P05AtanSeries.hi = N3.frac (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ba6c2309d764959e
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanH0) - ((q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanP6) / (13 : Rat))) = q11EdgeS002G021082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanH0) + ((q11EdgeS002G021082P05AtanDown * q11EdgeS002G021082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P05AtanUp - q11EdgeS002G021082P05AtanDown)) = q11EdgeS002G021082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a8c49584c4fd65c9 : q11EdgeS002G021082P05AtanShifted.lo = N3.frac (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3372aaa4d045f9e : q11EdgeS002G021082P05AtanShifted.hi = N3.frac (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanShifted_exact : atanS q11EdgeS002G021082P05AtanReduced = q11EdgeS002G021082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082P05AtanReduced q11EdgeS002G021082P05AtanRatio q11EdgeS002G021082P05AtanIndex q11EdgeS002G021082P05AtanSeries q11EdgeS002G021082P05AtanShifted
    q11EdgeS002G021082P05AtanIndex_exact q11EdgeS002G021082P05AtanRatio_exact q11EdgeS002G021082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P05AtanSeries.lo = N3.frac (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9cecdd10eaace45a
  have hBridge5 : q11EdgeS002G021082P05AtanSeries.hi = N3.frac (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ba6c2309d764959e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G021082P05AtanSeries.lo) = N3.frac (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G021082P05AtanSeries.hi) = N3.frac (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G021082P05AtanShifted.lo = N3.frac (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a8c49584c4fd65c9
  have hBridge17 : q11EdgeS002G021082P05AtanShifted.hi = N3.frac (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a3372aaa4d045f9e
  have hInt18 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G021082P05AtanSeries.lo) = q11EdgeS002G021082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G021082P05AtanSeries.hi) = q11EdgeS002G021082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G021082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_55212c5647ed937c : q11EdgeS002G021082P05AtanPositive.lo = N3.frac (1114374288478271003115501372345025130494364137353632420975452782371624915326073969519385702480760184761022896998529123989385607366223543884298982886489403907216127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02779ca0af7a2a4a : q11EdgeS002G021082P05AtanPositive.hi = N3.frac (1114374288479060005791412482866981804452094830523783297394678079885846790148248295426481528040122181131399833112613397924272154774961178638241059948809392180063489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G021082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P05AtanPositive_exact : atanP q11EdgeS002G021082P05AtanMagnitude = q11EdgeS002G021082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082P05AtanMagnitude q11EdgeS002G021082P05AtanReduced q11EdgeS002G021082P05AtanShifted q11EdgeS002G021082P05AtanPositive
    q11EdgeS002G021082P05AtanReduced_exact q11EdgeS002G021082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P05AtanMagnitude = N3.frac (3812903838302425589773) (446591088325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (446591088325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446591088324999999999 rfl
  have hInt7 : (1 : Int) * 446591088325000000000 < (3812903838302425589773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3366312749977425589772 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082P05AtanShifted.lo = N3.frac (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a8c49584c4fd65c9
  have hBridge24 : q11EdgeS002G021082P05AtanShifted.hi = N3.frac (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a3372aaa4d045f9e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (4684426282126153561034137742370034777051225579005497702349925104418289612660083367156650708229486166513246571237847772304690125834688349287815757589 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1114374288478271003115501372345025130494364137353632420975452782371624915326073969519385702480760184761022896998529123989385607366223543884298982886489403907216127 : Int) * 100000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P05AtanShifted.hi) = N3.frac (1114374288478271003115501372345025130494364137353632420975452782371624915326073969519385702480760184761022896998529123989385607366223543884298982886489403907216127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (4684426282084787097740213830249306809545560394663481684516568116585144675541056819390597760535859848864769960831881899371445172069127160483659464939 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1114374288479060005791412482866981804452094830523783297394678079885846790148248295426481528040122181131399833112613397924272154774961178638241059948809392180063489 : Int) * 200000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P05AtanShifted.lo) = N3.frac (1114374288479060005791412482866981804452094830523783297394678079885846790148248295426481528040122181131399833112613397924272154774961178638241059948809392180063489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082P05AtanPositive.lo = N3.frac (1114374288478271003115501372345025130494364137353632420975452782371624915326073969519385702480760184761022896998529123989385607366223543884298982886489403907216127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_55212c5647ed937c
  have hBridge46 : q11EdgeS002G021082P05AtanPositive.hi = N3.frac (1114374288479060005791412482866981804452094830523783297394678079885846790148248295426481528040122181131399833112613397924272154774961178638241059948809392180063489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_02779ca0af7a2a4a
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1114374288478271003115501372345025130494364137353632420975452782371624915326073969519385702480760184761022896998529123989385607366223543884298982886489403907216127 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1114374288478271003115501372345025130494364137353632420975452782371624915326073969519385702480760184761022896998529123989385607366223543884298982886489403907216127 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P05AtanShifted.hi) = q11EdgeS002G021082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (1114374288479060005791412482866981804452094830523783297394678079885846790148248295426481528040122181131399833112613397924272154774961178638241059948809392180063489 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1114374288479060005791412482866981804452094830523783297394678079885846790148248295426481528040122181131399833112613397924272154774961178638241059948809392180063489 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P05AtanShifted.lo) = q11EdgeS002G021082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082P05AtanValue_exact : atanI q11EdgeS002G021082P05AtanArgument = q11EdgeS002G021082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082P05AtanArgument q11EdgeS002G021082P05AtanMagnitude q11EdgeS002G021082P05AtanPositive q11EdgeS002G021082P05AtanValue
    q11EdgeS002G021082P05AtanMagnitude_exact q11EdgeS002G021082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P05AtanArgument = N3.frac (3812903838302425589773) (446591088325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (446591088325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446591088324999999999 rfl
  have hInt7 : (0 : Int) * 446591088325000000000 ≤ (3812903838302425589773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3812903838302425589773 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P05AtanPositive.lo = N3.frac (1114374288478271003115501372345025130494364137353632420975452782371624915326073969519385702480760184761022896998529123989385607366223543884298982886489403907216127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_55212c5647ed937c
  have hBridge10 : q11EdgeS002G021082P05AtanPositive.hi = N3.frac (1114374288479060005791412482866981804452094830523783297394678079885846790148248295426481528040122181131399833112613397924272154774961178638241059948809392180063489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_02779ca0af7a2a4a
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1598911263050 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (1114374288478271003115501372345025130494364137353632420975452782371624915326073969519385702480760184761022896998529123989385607366223543884298982886489403907216127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 395290708976042043385517506058767981414783897461854502288821043208657092241093297775503345463775387736585894294298548407917255298679527632811528199138270408343552 rfl
  have hInt13 : (1114374288478271003115501372345025130494364137353632420975452782371624915326073969519385702480760184761022896998529123989385607366223543884298982886489403907216127 : Int) * 1099511627776 < ((1598911263050 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 371022917171548975632296297565157234401417466980936076773781001285562387865458512125702471690672962575207864165412588155658783958225841780410871800861729591656447 rfl
  have hBridge14 : (rdn q11EdgeS002G021082P05AtanPositive.lo) = N3.frac (1598911263050) 1099511627776 := root129_rdn_cert (1598911263050 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1598911263052 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (1114374288479060005791412482866981804452094830523783297394678079885846790148248295426481528040122181131399833112613397924272154774961178638241059948809392180063489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 496494699339095938248127274246225432147978400234484973966199094469841229881000397462951873535475850909152209624783787110052809660776541829471629058772085415870463 rfl
  have hInt17 : (1114374288479060005791412482866981804452094830523783297394678079885846790148248295426481528040122181131399833112613397924272154774961178638241059948809392180063489 : Int) * 1099511627776 ≤ (1598911263052 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 269818926808495080769686529377699783668222964208305605096402950024378250225551412438253943618972499402641548834927349453523229596128827583750770941227914584129536 rfl
  have hBridge18 : (rup q11EdgeS002G021082P05AtanPositive.hi) = N3.frac (1598911263052) 1099511627776 := root129_rup_cert (1598911263052 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082P05AtanValue.lo = N3.frac (799455631525) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G021082P05AtanValue.hi = N3.frac (399727815763) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1598911263050 : Int) * 549755813888 = (799455631525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082P05AtanPositive.lo) = q11EdgeS002G021082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1598911263052 : Int) * 274877906944 = (399727815763 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082P05AtanPositive.hi) = q11EdgeS002G021082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082P05 : EV := ⟨⟨((-339048936889 : Rat) / 549755813888), ((-678097873775 : Rat) / 1099511627776)⟩, ⟨((929848854665 : Rat) / 2199023255552), ((929848854667 : Rat) / 2199023255552)⟩, ⟨((799455631525 : Rat) / 549755813888), ((399727815763 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G021082P05AtU_exact : edge q11EdgeS002G021082P05U q11EdgeS002G021082Y = q11EdgeS002G021082P05 := by
  refine q11Edge082_exact q11EdgeS002G021082P05U q11EdgeS002G021082Y q11EdgeS002G021082P05LogArgument q11EdgeS002G021082P05AtanArgument q11EdgeS002G021082P05LogValue q11EdgeS002G021082P05AtanValue q11EdgeS002G021082P05
    q11EdgeS002G021082P05LogArgument_exact q11EdgeS002G021082P05AtanArgument_exact q11EdgeS002G021082P05LogValue_exact q11EdgeS002G021082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P05U = N3.frac (3812903838302425589773) (2515212799158773322500) := rfl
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
  have hInt18 : (0 : Int) * 2515212799158773322500 ≤ (3812903838302425589773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3812903838302425589773 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082P05LogValue.lo = N3.frac (929848854665) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G021082P05LogValue.hi = N3.frac (929848854667) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (929848854665 : Int) * (2199023255552 : Int) = (929848854665 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.lo) = N3.frac (929848854665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (929848854667 : Int) * (2199023255552 : Int) = (929848854667 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.hi) = N3.frac (929848854667) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082P05AtanValue.lo = N3.frac (799455631525) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G021082P05AtanValue.hi = N3.frac (399727815763) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((929848854665 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1269174400887 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1269174400887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3812903838302425589773 : Int) * (-1269174400887 : Int) * (5531011438012184438586757611520000 : Int) = (-4839239944617223721019044909328651 : Int) * 2515212799158773322500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4839239944617223721019044909328651) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (799455631525 : Int) * (4321102685947019092645904384 : Int) = (1115718001719687279517578125 : Int) * 1006085119663509329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082P05AtanValue.lo) = N3.frac (1115718001719687279517578125) (4321102685947019092645904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4839239944617223721019044909328651 : Int) * 4321102685947019092645904384 + (1115718001719687279517578125 : Int) * 5531011438012184438586757611520000) * (5531011438012184438586757611520000 : Int) = (-3411120902416024003236544909328651 : Int) * 5531011438012184438586757611520000 * 4321102685947019092645904384 := rfl
  have hBridge57 : ((q11EdgeS002G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P05AtanValue.lo)) = N3.frac (-3411120902416024003236544909328651) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((929848854667 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1269174400885 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1269174400885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2515212799158773322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1106202287602436887717351522304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3812903838302425589773 : Int) * (-1269174400885 : Int) * (1106202287602436887717351522304000 : Int) = (-967847988921919582668488011629821 : Int) * 2515212799158773322500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.hi) - (1 : Rat))) = N3.frac (-967847988921919582668488011629821) (1106202287602436887717351522304000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2160551342973509546322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (399727815763 : Int) * (2160551342973509546322952192 : Int) = (557859000860541438334296875 : Int) * 1006085119663509329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082P05AtanValue.hi) = N3.frac (557859000860541438334296875) (2160551342973509546322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1106202287602436887717351522304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2160551342973509546322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1106202287602436887717351522304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-967847988921919582668488011629821 : Int) * 2160551342973509546322952192 + (557859000860541438334296875 : Int) * 1106202287602436887717351522304000) * (1106202287602436887717351522304000 : Int) = (-682224180481322366241328011629821 : Int) * 1106202287602436887717351522304000 * 2160551342973509546322952192 := rfl
  have hBridge77 : ((q11EdgeS002G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P05AtanValue.hi)) = N3.frac (-682224180481322366241328011629821) (1106202287602436887717351522304000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5531011438012184438586757611520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-678097873778 : Int) * 5531011438012184438586757611520000 ≤ (-3411120902416024003236544909328651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1679911718357569932698330358349824 rfl
  have hInt80 : (-3411120902416024003236544909328651 : Int) * 1099511627776 < ((-678097873778 : Int)+1) * 5531011438012184438586757611520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3851099719654614505888427253170175 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P05AtanValue.lo))) = N3.frac (-678097873778) 1099511627776 := root129_rdn_cert (-678097873778 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1106202287602436887717351522304000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-678097873775 : Int)-1) * 1106202287602436887717351522304000 < (-682224180481322366241328011629821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193336286368324425269294246395903 rfl
  have hInt84 : (-682224180481322366241328011629821 : Int) * 1099511627776 ≤ (-678097873775 : Int) * 1106202287602436887717351522304000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 912866001234112462448057275908096 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P05AtanValue.hi))) = N3.frac (-678097873775) 1099511627776 := root129_rup_cert (-678097873775 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082P05.g.lo = N3.frac (-339048936889) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-678097873778 : Int) * 549755813888 = (-339048936889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P05AtanValue.lo))) = q11EdgeS002G021082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082P05.g.hi = N3.frac (-678097873775) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-678097873775 : Int) * 1099511627776 = (-678097873775 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P05AtanValue.hi))) = q11EdgeS002G021082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082P05.l.lo = N3.frac (929848854665) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (929848854665 : Int) * 2199023255552 = (929848854665 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.lo) = q11EdgeS002G021082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082P05.l.hi = N3.frac (929848854667) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (929848854667 : Int) * 2199023255552 = (929848854667 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P05LogValue.hi) = q11EdgeS002G021082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082P05.a.lo = N3.frac (799455631525) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (799455631525 : Int) * 549755813888 = (799455631525 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G021082P05AtanValue.lo = q11EdgeS002G021082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082P05.a.hi = N3.frac (399727815763) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (399727815763 : Int) * 274877906944 = (399727815763 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G021082P05AtanValue.hi = q11EdgeS002G021082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082P05_exact : edge (q11EdgeS002G021082X - pinnedEdge 5) q11EdgeS002G021082Y = q11EdgeS002G021082P05 := by
  rw [q11EdgeS002G021082P05U_exact]
  exact q11EdgeS002G021082P05AtU_exact

end Li2Lean.P0.Q11Data
end
